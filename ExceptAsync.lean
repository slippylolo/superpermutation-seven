import ThirdReady
import ParallelLists
namespace Seven.Except

def checkBatch (body : String) (cols : List Nat) :=
  let xs := thirds body
  Tables.parallelLists xs Third.fast && xs.map Third.index == cols

theorem goodBatch (ok : checkBatch body cols = true) : GoodList cols := by
  obtain ⟨all, same⟩ := Bool.and_eq_true_iff.mp ok
  exact block_ok (xs:=thirds body) (Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mpr (fun x hx =>
      Third.fast_ok (List.all_eq_true.mp (Tables.checkedLists _ _ all) x hx)), same⟩)

def checkBackup (ts : List Ticket) (body : String) :=
  let rs := parseRev body
  decide (ts.length ≤ rs.length) &&
    Tables.parallelLists (ts.zip rs) (fun a => okTicket a.1 a.2)

private theorem unzip (sz : ts.length ≤ rs.length)
    (ok : (ts.zip rs).all (fun a => okTicket a.1 a.2)=true) :
    reserveOK ts rs=true := by
  induction ts generalizing rs with
  | nil => simp [reserveOK]
  | cons t ts ih =>
    cases rs with
    | nil => simp at sz
    | cons r rs =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at ok
      simp only [reserveOK,Bool.and_eq_true]
      exact ⟨ok.1,ih (by simpa using sz) ok.2⟩

theorem backupReady (ok : checkBackup ts body=true) :
    reserveOK ts (parseRev body)=true := by
  obtain ⟨sz, paid⟩ := Bool.and_eq_true_iff.mp ok
  exact unzip (of_decide_eq_true sz) (Tables.checkedLists _ _ paid)
end Seven.Except
