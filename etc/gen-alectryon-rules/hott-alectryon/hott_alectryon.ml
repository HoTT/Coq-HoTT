(* An fcc completion hook for Alectryon's coq.io.json frontend.  Emit only
   the source fragments and focused goals, without serializing Rocq ASTs. *)
open Fleche

module Goal = Coq.Goals.Reified_goal

let optional f = function None -> `Null | Some x -> f x
let string s = `String s
let pp p = string (Coq.Pp_t.to_string p)

let hypothesis (h : Coq.Pp_t.t Goal.hyp) =
  `Assoc [ "_type", `String "hypothesis";
           "names", `List (List.map string h.names);
           "body", optional pp h.def;
           "type", pp h.ty ]

let goal (g : Coq.Pp_t.t Goal.t) =
  `Assoc [ "_type", `String "goal";
           "name", optional (fun n -> string (Libnames.string_of_path n)) g.info.name;
           "conclusion", pp g.ty;
           "hypotheses", `List (List.map hypothesis g.hyps) ]

(* Flèche's interactive printer substitutes "printer failed!" on error.
   Retry without notation instead, e.g. for some terms in Categories.Yoneda.
   The enclosing Info.Goals.goals protects the fallback printer. *)
let print_term ~token env sigma term =
  match Coq.Print.pr_letype_env ~token ~goal_concl_style:true env sigma term with
  | { r = Completed (Ok p); _ } -> p
  | { r = Completed (Error _); _ } ->
    let flags = PrintingFlags.make_raw (PrintingFlags.current ()) in
    Printer.pr_letype_env ~flags env sigma term
  | { r = Interrupted; _ } -> failwith "Goal printing interrupted"

let goals ~token ~uri (node : Doc.Node.t) =
  let error msg =
    failwith (Format.asprintf "%a:%a: %s" Lang.LUri.File.pp uri
                Lang.Range.pp node.range msg)
  in
  let result = Info.Goals.goals ~token ~pr:print_term ~compact:true ~st:node.state in
  match result.r with
  | Completed (Ok None) -> []
  | Completed (Ok (Some gs)) -> List.map goal gs.goals
  | Completed (Error (Anomaly { msg; _ } | User { msg; _ })) ->
    error (Coq.Pp_t.to_string msg)
  | Interrupted -> error "Goal extraction interrupted"

let document ~token (doc : Doc.t) =
  (* Flèche's offsets are UTF-8 byte offsets, just like String.sub.  Keep
     gaps between nodes and trailing text so the source round-trips. *)
  let source = doc.contents.raw in
  let length = String.length source in
  let slice i j = `String (String.sub source i (j - i)) in
  let text i j acc =
    if i = j then acc
    else `Assoc [ "_type", `String "text"; "contents", slice i j ] :: acc
  in
  let add_node (pos, acc) (node : Doc.Node.t) =
    (* The initialization feedback node covers the first line, which may
       overlap the first command. Neither it nor EOF is a sentence. *)
    match node.ast with
    | None -> pos, acc
    | Some _ ->
      let start = node.range.start.offset in
      let stop = node.range.end_.offset in
      let sentence =
        `Assoc [ "_type", `String "sentence";
                 "contents", slice start stop;
                 "messages", `List [];
                 "goals", `List (goals ~token ~uri:doc.uri node) ]
      in
      stop, sentence :: text pos start acc
  in
  let pos, acc = List.fold_left add_node (0, []) doc.nodes in
  `List [`List (List.rev (text pos length acc))]

let completed ~io:_ ~token ~(doc : Doc.t) =
  (* Flèche also calls completion hooks on failed or recovered documents.
     Leave reporting those errors to fcc; do not publish partial output. *)
  match doc.completed with
  | Yes _ when not (List.exists Lang.Diagnostic.is_error (Doc.diags doc)) ->
    Yojson.Basic.to_file (Sys.getenv "ALECTRYON_OUTPUT") (document ~token doc)
  | _ -> ()

let () = Theory.Register.Completed.add completed
