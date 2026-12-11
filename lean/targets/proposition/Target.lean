import Mathlib

def wishpool_target_prop : Prop :=
  ∀ a h d k : ℕ,
    0 < d → Nat.Coprime a d → 1 < k → k < a → 1 < h →
    3 ≤ k → k ≤ a - 2 →
    let generators (i : Fin (k + 1)) : ℕ :=
      if i = 0 then a else a * h + i.val * d
    let Factorizations (n : ℕ) :=
      {z : Fin (k + 1) → ℕ // Finset.univ.sum (fun i => z i * generators i) = n}
    let distance (z w : Fin (k + 1) → ℕ) : ℕ :=
      max
        (Finset.univ.sum (fun i => z i - min (z i) (w i)))
        (Finset.univ.sum (fun i => w i - min (z i) (w i)))
    ∃ n : ℕ, Nonempty (Factorizations n) ∧
      IsLeast
        {B : ℕ | ∀ z w : Factorizations n,
          Relation.ReflTransGen
            (fun (u v : Factorizations n) => distance u.val v.val ≤ B) z w}
        2
