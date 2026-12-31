import SevenPlus.Scan
namespace Seven.ZeroLoss

@[noinline] def lookup (a : Array (Array α)) (f : Nat → Nat → α) (i j : Nat) : α :=
  if h : i < a.size then
    if h' : j < a[i].size then a[i][j] else f i j
  else f i j

def cache (n : Nat) (f : Nat → Nat → α) : Array (Array α) :=
  Array.ofFn (fun i : Fin 5040 => Array.ofFn (fun j : Fin n => f i.val j.val))

theorem lookup_cache (n : Nat) (f : Nat → Nat → α) : lookup (cache n f) f = f := by
  funext i j
  simp [lookup,cache]

@[noinline] def stored (t : Fast.Table) : Fast.Table :=
  { t with next := lookup (cache 5 t.next) t.next,
           get := lookup (cache 7 t.get) t.get }

theorem stored_eq (t : Fast.Table) : stored t = t := by simp [stored,lookup_cache]
end Seven.ZeroLoss
