(*An extra item of the forward half (31.2), stored with premises: what the limit stops at it is
  named under it too (CONCEPT_EXTRACTION_OWN_STEPS_PLAN.md 3.9), so that the item handed over
  continues it.  Apart from Own_Steps_Item, as premised_item/probes/P/PI_Fwd.thy has it: there
  mh's item bag (mh.mf ?x), with rc and cms declared, puts scm undefined \<Longrightarrow> pt Pc into the
  theory's table before any hand-over.  rc, a rule about an arbitrary structure with another
  premise, gives tbag at a stand-in: on bag Ba the item tbag Ba \<Longrightarrow> comm_monoid undefined is
  stored.  Under comm_monoid the forward-use rule cmr and the row cms, which gives scm, whose list
  has pt Pc: "cms was applied" shows as the new entry scm undefined \<Longrightarrow> pt Pc.  What the
  hand-overs leave goes to own_steps_item_extra.out*)
theory Own_Steps_Extra
  imports Own_Steps_Base
begin

concept 'a pt = pv :: "'a set"
axiomatization Pc :: "int pt"
concept 'a tbag = "'a bag" + assumes tx: "comm_monoid (undefined :: int monoid)"
concept 'a scm = "'a comm_monoid" + assumes cx: "pt (Pc :: int pt)"

axiomatization relm :: "'a monoid \<Rightarrow> bool"
  where rc: "bag B \<Longrightarrow> relb B \<Longrightarrow> tbag B"
    and cmr: "comm_monoid M \<Longrightarrow> relm M"
    and cms: "comm_monoid M \<Longrightarrow> scm M"

declare rc [concept_intro] and cmr [concept_extraction] and cms [concept_intro]

lemma True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_item_extra.out";
    val ctxt0 = \<^context>;
    val item = "tbag Ba \<Longrightarrow> comm_monoid (undefined :: int monoid)";
    val by_cms = "scm (undefined :: int monoid) \<Longrightarrow> pt Pc";
    val _ = [0, 1, 2, 3] |> List.app (fn n =>
      let
        val at = " at " ^ string_of_int n;
        val a = OS.hand note "the fact" n "bag Ba" ctxt0;
        val b = OS.next note "the stored item" n item a;
        val c = OS.next note "the stored item again" n item b;
      in
        check ("the fact" ^ at ^ ": the extra item stored, its batch stopped; cms's entry not " ^
            "in the table")
          (OS.has_rule a "comm_monoid (undefined :: int monoid)" item andalso
            not (OS.no_pieces a) andalso not (OS.has_rule a "pt Pc" by_cms));
        check ("the stored item" ^ at ^ ": it continues the piece, cms applied, none left")
          (OS.continued_at ctxt0 1 item b andalso OS.adds b by_cms andalso
            OS.no_pieces b andalso OS.quiet b);
        check ("the stored item again" ^ at ^ ": nothing") (OS.silent c)
      end);
    val _ = finish ();
  \<close>
  show True ..
qed

end
