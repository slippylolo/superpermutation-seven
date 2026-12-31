import SevenPlus.RejectLong
namespace Seven.Cuts.Early.Interval

def ShortReduction :=
  ∀ (q : Config) {ks ss ps act}, Ledger q.p q.ws ks ss ps act →
    discounted q.p q.ws ≤ 136 → ∃ u, longTest (ks++ss) u

theorem effective137 (short : ShortReduction) (arms : NormalLongTests)
    (bridges : BridgeTests) (q : Config) (h : Ledger q.p q.ws ks ss ps act) :
    137 ≤ discounted q.p q.ws := by
  by_cases low : discounted q.p q.ws ≤ 136
  · obtain ⟨u,yes⟩ := short q h low
    exact False.elim (rejectLong (longOfNormal arms) bridges q h low u yes)
  · omega

theorem lower5901 (short : ShortReduction) (arms : NormalLongTests) (bridges : BridgeTests) :
    Almanac.LowerBoundAt 7 5901 := by
  intro w sup
  obtain ⟨p,ws,ks,ss,ps,act,ne,sp,tr,len,h⟩ := wordLedger w sup
  have lo : 137 ≤ discounted p ws := effective137 short arms bridges ⟨p,ws,ne,sp,tr⟩ h
  have hi := h.discount
  omega

end Seven.Cuts.Early.Interval
