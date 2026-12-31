import ThreeClose
import TwinProof
namespace Seven.PositiveBridge.High.Twin
open Cuts Elastic ClassTree Flux
def Improved (q : Config) := ∀ j∈q.ws, 0<gain j → 30≤Early.slack j ∧ 75≤debt j

theorem improved (h : Candidate q) (s : Sharp q) (small : tables [(32,8)] cs)
    (trio : tables [(36,10),(38,11),(40,12)] ps) : Improved q := by
  intro j m p
  obtain ⟨x,y⟩:=s j m p
  refine ⟨?_,y⟩
  by_cases big : 30≤Early.slack j
  · exact big
  have a:=numbers h s (w:=j) (by simp [active,m,p])
  have r:=positiveRange q h m p
  have b:=avoids small h m p r
  have c:=avoids trio h m p r
  unfold CandidateNumbers Early.slack at *
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at b c
  omega

theorem Improved.sharp (s : Improved q) : Sharp q := by
  intro j m p
  obtain ⟨a,b⟩:=s j m p
  exact ⟨by omega,b⟩

theorem levels (s : Improved q) (m : j∈q.ws) (p : 0<gain j) :
    30≤bill 1 2 j ∧ 75≤bill 3 8 j ∧ 53≤bill 2 5 j ∧ 83≤bill 3 7 j := by
  obtain ⟨a,b⟩:=s j m p
  unfold bill
  unfold Early.slack at a
  unfold debt at b
  omega

theorem pieces (h : Candidate q) (f : Improved q) (two : positives q.ws=2) (cut : Partition q.p ks) :
    ks.length≤2 := by
  have cap:=(Flux.allowance h f.sharp two cut).1
  by_cases yes:ks.length≤2
  · exact yes
  obtain ⟨_,a,b,e,th⟩:=threePieces h f.sharp two cut (by omega)
  have pair (v : List V) (u : v∈active q.ws) : 30≤cycleCost v-2*gain v := by
    obtain ⟨m,p⟩:=List.mem_filter.mp u
    have:= (f _ m (of_decide_eq_true p)).1
    unfold Early.slack at this
    omega
  have ab:=pair a (by simp [e])
  have ba:=pair b (by simp [e])
  rcases th with th|th <;>
    simp only [Six,six,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at th <;>omega
private theorem purePay (w : Strings) (a b : Int) (ok : ∀ j∈w,cycleCost j=1 ∧ j.length=6) :
    total (bill a b) w = a*w.length := by
  induction w with
  | nil => simp [total]
  | cons j ws ih =>
    obtain ⟨c,n⟩:=ok j (.head _)
    rw [total_cons,ih (fun _ m=>ok _ (.tail _ m))]
    simp [bill,gain,mass,c,n,Int.mul_add,Int.add_comm]

structure Credit (k a : Nat) (j : List V) : Prop where
  slack : cycleCost j-2*gain j + a + 6*k ≤ 48
  eighth : 3*cycleCost j-8*gain j + 3*a ≤ 99
  fifth : 2*cycleCost j-5*gain j + 2*a + 4*k ≤ 73
  seventh : 3*cycleCost j-7*gain j + 3*a + 12*k ≤ 121

theorem credit (cfg : Candidate q) (h : Improved q) (two : positives q.ws=2)
    (cut : Partition q.p ks) (m : j∈q.ws) (p : 0<gain j) : Credit ks.length (passiveCount q) j := by
  have pc:=pieces cfg h two cut
  have b:=wholeBills q (by rw [cfg.2.2.1];omega) cut
  have o:=pureShape cfg h.sharp two
  have f := complement m p two (fun _ m p=>(levels h m p).1)
  have g := complement m p two (fun _ m p=>(levels h m p).2.1)
  have i := complement m p two (fun _ m p=>(levels h m p).2.2.1)
  have l := complement m p two (fun _ m p=>(levels h m p).2.2.2)
  rw [purePay _ _ _ o] at f g i l
  simp only [bill] at f g i l
  unfold passiveCount
  constructor <;> omega

theorem allowance (cfg : Candidate q) (h : Improved q) (two : positives q.ws=2)
    (cut : Partition q.p ks) :
    ks.length≤2 ∧ passiveCount q≤8 ∧ passiveCount q+4*ks.length≤12 := by
  have pc:=pieces cfg h two cut
  have b:=wholeBills q (by rw [cfg.2.2.1];omega) cut
  have o:=pureShape cfg h.sharp two
  have i:= factor q.ws (fun _ m p=>(levels h m p).2.1)
  have l:= factor q.ws (fun _ m p=>(levels h m p).2.2.2)
  rw [purePay _ _ _ o,two] at i l
  unfold passiveCount
  omega
end Seven.PositiveBridge.High.Twin
