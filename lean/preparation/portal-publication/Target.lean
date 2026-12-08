import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card

/- The definitions follow TrureTuring's FishburnDefs and NonnestingDefs
   (Apache-2.0), revision 83f09341cbb0bcc9a12ebf34cc5329ef751faf20. -/

/-- A Fishburn permutation has no adjacent ascent whose first entry has its
immediate predecessor in value at a later position. Indices start at zero. -/
def EggeFishburnFiveLetter.isFishburn (p : List ℕ) : Prop :=
  ∀ i j, i + 1 < j → j < p.length →
    ¬ (p.getD i 0 = p.getD j 0 + 1 ∧ p.getD j 0 + 1 < p.getD (i + 1) 0)

/-- A classical permutation pattern occurs if assigning strictly increasing
values to its ranks yields a sublist of the permutation. -/
def EggeFishburnFiveLetter.occurs (pattern p : List ℕ) : Prop :=
  let ranks := pattern.foldr max 0
  ∃ value : ℕ → ℕ,
    (∀ r, 1 ≤ r → r < ranks → value r < value (r + 1)) ∧
    (∀ r, 1 ≤ r → r ≤ ranks → value r ∈ p) ∧
    (pattern.map value).Sublist p

/-- Fishburn permutations of the integers from 1 through n that avoid
every listed classical pattern. -/
def EggeFishburnFiveLetter.avoiders (n : ℕ) (patterns : List (List ℕ)) : Set (List ℕ) :=
  {p | p.Perm (List.range' 1 n) ∧ EggeFishburnFiveLetter.isFishburn p ∧
    ∀ pattern ∈ patterns, ¬ EggeFishburnFiveLetter.occurs pattern p}

/-- Egge, arXiv:2208.01484v1, Conjecture 10.17, equation (43). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (EggeFishburnFiveLetter.avoiders n [[3, 2, 1], [1, 4, 2, 5, 3]]).ncard =
      2 ^ n - Nat.choose n 2 - 1 ∧
    (EggeFishburnFiveLetter.avoiders n [[3, 2, 1], [2, 1, 3, 5, 4]]).ncard =
      2 ^ n - Nat.choose n 2 - 1
