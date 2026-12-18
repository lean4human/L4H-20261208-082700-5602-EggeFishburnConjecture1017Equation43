import Mathlib
import Target

theorem EF.g_eq (w : List ℕ) (i : ℕ) (hi : i < w.length) : w.getD i 0 = w[i] :=
  List.getD_eq_getElem w 0 hi

theorem EF.g_mem (w : List ℕ) (i : ℕ) (hi : i < w.length) : w.getD i 0 ∈ w := by
  rw [EF.g_eq w i hi]; exact List.getElem_mem hi

theorem EF.idx_lt (w : List ℕ) (x : ℕ) (hx : x ∈ w) : w.idxOf x < w.length :=
  List.idxOf_lt_length_of_mem hx

theorem EF.idx_get (w : List ℕ) (x : ℕ) (hx : x ∈ w) : w.getD (w.idxOf x) 0 = x := by
  rw [EF.g_eq w _ (EF.idx_lt w x hx)]
  exact List.getElem_idxOf _

theorem EF.idx_unique (w : List ℕ) (hnd : w.Nodup) (x : ℕ) (i : ℕ) (hi : i < w.length)
    (h : w.getD i 0 = x) : w.idxOf x = i := by
  have hx : x ∈ w := h ▸ EF.g_mem w i hi
  have h1 := EF.idx_lt w x hx
  have h2 := EF.idx_get w x hx
  rw [EF.g_eq w _ h1] at h2
  rw [EF.g_eq w i hi] at h
  exact hnd.getElem_inj_iff.mp (h2.trans h.symm)

theorem EF.chain (v : ℕ → ℕ) (R : ℕ) (h : ∀ r, 1 ≤ r → r < R → v r < v (r + 1)) :
    ∀ a b, 1 ≤ a → a < b → b ≤ R → v a < v b := by
  intro a b ha hab hb
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_ge a b with hlt | hge
    · have h1 := ih hlt (by omega)
      have h2 := h b (by omega) (by omega)
      omega
    · have hab' : a = b := by omega
      subst hab'
      exact h a ha (by omega)

theorem EF.perm_facts (n : ℕ) (w : List ℕ) (hp : w.Perm (List.range' 1 n)) :
    w.length = n ∧ w.Nodup ∧ ∀ x, x ∈ w ↔ 1 ≤ x ∧ x ≤ n := by
  refine ⟨?_, hp.nodup_iff.mpr (List.nodup_range' ), ?_⟩
  · rw [hp.length_eq, List.length_range']
  · intro x
    rw [hp.mem_iff, List.mem_range'_1]
    omega

theorem EF.sorted_pair (L : List ℕ) (hs : L.Pairwise (· < ·)) (a b : ℕ) (ha : a < L.length)
    (hb : b < L.length) (hab : a < b) : L[a] < L[b] :=
  (List.pairwise_iff_getElem.mp hs) a b ha hb hab

theorem EF.sorted_sublist (L l : List ℕ) (hs : L.Pairwise (· < ·)) (h : List.Sublist l L) :
    l.Pairwise (· < ·) :=
  hs.sublist h

theorem EF.single_take (w : List ℕ) (a : ℕ) (ha : a < w.length) :
    List.Sublist [w.getD a 0] (w.take (a + 1)) := by
  rw [EF.g_eq w a ha, ← List.take_concat_get' w a ha]
  exact List.sublist_append_right _ _

theorem EF.take_take (w : List ℕ) (a b : ℕ) (h : a ≤ b) : List.Sublist (w.take a) (w.take b) :=
  (List.take_sublist_take_left h)

theorem EF.pair_at (w : List ℕ) (i j : ℕ) (hij : i < j) (hj : j < w.length) :
    List.Sublist [w.getD i 0, w.getD j 0] w := by
  have h1 : List.Sublist [w.getD i 0] (w.take j) :=
    (EF.single_take w i (by omega)).trans (List.take_sublist_take_left (by omega))
  have h2 : [w.getD i 0, w.getD j 0] = [w.getD i 0] ++ [w.getD j 0] := rfl
  rw [h2]
  have h3 : List.Sublist ([w.getD i 0] ++ [w.getD j 0]) (w.take j ++ [w.getD j 0]) :=
    h1.append (List.Sublist.refl _)
  refine h3.trans ?_
  have hj' : j < w.length := hj
  have : w.take (j + 1) = w.take j ++ [w.getD j 0] := by
    rw [EF.g_eq w j hj, List.take_concat_get' w j hj]
  rw [← this]
  exact List.take_sublist _ _

theorem EF.triple_at (w : List ℕ) (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < w.length) :
    List.Sublist [w.getD i 0, w.getD j 0, w.getD k 0] w := by
  have h1 : List.Sublist [w.getD i 0, w.getD j 0] (w.take k) := by

    have hpair := EF.pair_at (w.take k) i j hij (by rw [List.length_take]; omega)
    have e1 : (w.take k).getD i 0 = w.getD i 0 := by
      rw [EF.g_eq _ i (by rw [List.length_take]; omega), EF.g_eq w i (by omega)]
      simp
    have e2 : (w.take k).getD j 0 = w.getD j 0 := by
      rw [EF.g_eq _ j (by rw [List.length_take]; omega), EF.g_eq w j (by omega)]
      simp
    rw [e1, e2] at hpair
    exact hpair
  have h2 : [w.getD i 0, w.getD j 0, w.getD k 0] = [w.getD i 0, w.getD j 0] ++ [w.getD k 0] := rfl
  rw [h2]
  have h3 := h1.append (List.Sublist.refl [w.getD k 0])
  refine h3.trans ?_
  have : w.take (k + 1) = w.take k ++ [w.getD k 0] := by
    rw [EF.g_eq w k hk, List.take_concat_get' w k hk]
  rw [← this]
  exact List.take_sublist _ _

theorem EF.quad_at (w : List ℕ) (i j k l : ℕ) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hl : l < w.length) :
    List.Sublist [w.getD i 0, w.getD j 0, w.getD k 0, w.getD l 0] w := by
  have h1 : List.Sublist [w.getD i 0, w.getD j 0, w.getD k 0] (w.take l) := by
    have ht := EF.triple_at (w.take l) i j k hij hjk (by rw [List.length_take]; omega)
    have e : ∀ a, a < l → (w.take l).getD a 0 = w.getD a 0 := by
      intro a ha
      rw [EF.g_eq _ a (by rw [List.length_take]; omega), EF.g_eq w a (by omega)]
      simp
    rw [e i (by omega), e j (by omega), e k (by omega)] at ht
    exact ht
  have h2 : [w.getD i 0, w.getD j 0, w.getD k 0, w.getD l 0] =
      [w.getD i 0, w.getD j 0, w.getD k 0] ++ [w.getD l 0] := rfl
  rw [h2]
  refine (h1.append (List.Sublist.refl [w.getD l 0])).trans ?_
  have : w.take (l + 1) = w.take l ++ [w.getD l 0] := by
    rw [EF.g_eq w l hl, List.take_concat_get' w l hl]
  rw [← this]
  exact List.take_sublist _ _

theorem EF.extract (l w : List ℕ) (h : List.Sublist l w) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ ix, ix < l.length → f ix < w.length ∧ l[ix]? = some (w.getD (f ix) 0) := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp h
  refine ⟨f, f.strictMono, ?_⟩
  intro ix hix
  have := hf ix
  simp [List.getElem?_eq_getElem hix] at this
  have hs : some (l[ix]'hix) = w[(f ix)]? := this
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hs.symm
  refine ⟨hlt, ?_⟩
  rw [EF.g_eq w (f ix) hlt]
  rw [List.getElem?_eq_getElem hix]
  simp [heq]

theorem EF.extract3 (w : List ℕ) (a b c : ℕ) (h : List.Sublist [a, b, c] w) :
    ∃ i j k, i < j ∧ j < k ∧ k < w.length ∧ w.getD i 0 = a ∧ w.getD j 0 = b ∧ w.getD k 0 = c := by
  obtain ⟨f, hf, hget⟩ := EF.extract [a, b, c] w h
  have h0 := hget 0 (by simp)
  have h1 := hget 1 (by simp)
  have h2 := hget 2 (by simp)
  simp at h0 h1 h2
  refine ⟨f 0, f 1, f 2, hf (by omega), hf (by omega), h2.1, ?_, ?_, ?_⟩
  · exact h0.2.symm
  · exact h1.2.symm
  · exact h2.2.symm

theorem EF.extract4 (w : List ℕ) (a b c d : ℕ) (h : List.Sublist [a, b, c, d] w) :
    ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < w.length ∧
      w.getD i 0 = a ∧ w.getD j 0 = b ∧ w.getD k 0 = c ∧ w.getD l 0 = d := by
  obtain ⟨f, hf, hget⟩ := EF.extract [a, b, c, d] w h
  have h0 := hget 0 (by simp)
  have h1 := hget 1 (by simp)
  have h2 := hget 2 (by simp)
  have h3 := hget 3 (by simp)
  simp at h0 h1 h2 h3
  refine ⟨f 0, f 1, f 2, f 3, hf (by omega), hf (by omega), hf (by omega), h3.1, ?_, ?_, ?_, ?_⟩
  · exact h0.2.symm
  · exact h1.2.symm
  · exact h2.2.symm
  · exact h3.2.symm

def EF.Has321 (w : List ℕ) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ k < w.length ∧
    w.getD k 0 < w.getD j 0 ∧ w.getD j 0 < w.getD i 0

def EF.Has1243 (w : List ℕ) : Prop :=
  ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < w.length ∧
    w.getD i 0 < w.getD j 0 ∧ w.getD j 0 < w.getD l 0 ∧ w.getD l 0 < w.getD k 0

def EF.Has2134 (w : List ℕ) : Prop :=
  ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < w.length ∧
    w.getD j 0 < w.getD i 0 ∧ w.getD i 0 < w.getD k 0 ∧ w.getD k 0 < w.getD l 0

theorem EF.occurs321_iff (w : List ℕ) : EggeFishburnFiveLetter.occurs [3, 2, 1] w ↔ EF.Has321 w := by
  have hr : ([3, 2, 1] : List ℕ).foldr max 0 = 3 := rfl
  constructor
  · rintro ⟨v, hmono, hmem, hsub⟩
    simp only [hr] at hmono
    have e : [3, 2, 1].map v = [v 3, v 2, v 1] := rfl
    rw [e] at hsub
    obtain ⟨i, j, k, hij, hjk, hk, hi', hj', hk'⟩ := EF.extract3 w _ _ _ hsub
    refine ⟨i, j, k, hij, hjk, hk, ?_, ?_⟩
    · rw [hk', hj']; exact hmono 1 (by omega) (by omega)
    · rw [hj', hi']; exact hmono 2 (by omega) (by omega)
  · rintro ⟨i, j, k, hij, hjk, hk, h1, h2⟩
    refine ⟨fun r => if r = 1 then w.getD k 0 else if r = 2 then w.getD j 0 else w.getD i 0,
      ?_, ?_, ?_⟩
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r <;> simp_all
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r
      all_goals (first
        | exact EF.g_mem w i (by omega)
        | exact EF.g_mem w j (by omega)
        | exact EF.g_mem w k (by omega)
        | exact EF.g_mem w l (by omega))
    · have e : [3, 2, 1].map (fun r => if r = 1 then w.getD k 0 else if r = 2 then w.getD j 0 else w.getD i 0)
          = [w.getD i 0, w.getD j 0, w.getD k 0] := by simp
      rw [e]
      exact EF.triple_at w i j k hij hjk hk

theorem EF.occurs1243_iff (w : List ℕ) : EggeFishburnFiveLetter.occurs [1, 2, 4, 3] w ↔ EF.Has1243 w := by
  have hr : ([1, 2, 4, 3] : List ℕ).foldr max 0 = 4 := rfl
  constructor
  · rintro ⟨v, hmono, hmem, hsub⟩
    simp only [hr] at hmono
    have e : [1, 2, 4, 3].map v = [v 1, v 2, v 4, v 3] := rfl
    rw [e] at hsub
    obtain ⟨i, j, k, l, hij, hjk, hkl, hl, hi', hj', hk', hl'⟩ := EF.extract4 w _ _ _ _ hsub
    refine ⟨i, j, k, l, hij, hjk, hkl, hl, ?_, ?_, ?_⟩
    · rw [hi', hj']; exact hmono 1 (by omega) (by omega)
    · rw [hj', hl']; exact EF.chain v 4 hmono 2 3 (by omega) (by omega) (by omega)
    · rw [hl', hk']; exact hmono 3 (by omega) (by omega)
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
    refine ⟨fun r => if r = 1 then w.getD i 0 else if r = 2 then w.getD j 0 else
      if r = 3 then w.getD l 0 else w.getD k 0, ?_, ?_, ?_⟩
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r <;> simp_all
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r
      all_goals (first
        | exact EF.g_mem w i (by omega)
        | exact EF.g_mem w j (by omega)
        | exact EF.g_mem w k (by omega)
        | exact EF.g_mem w l (by omega))
    · have e : [1, 2, 4, 3].map (fun r => if r = 1 then w.getD i 0 else if r = 2 then w.getD j 0 else
          if r = 3 then w.getD l 0 else w.getD k 0)
          = [w.getD i 0, w.getD j 0, w.getD k 0, w.getD l 0] := by simp
      rw [e]
      exact EF.quad_at w i j k l hij hjk hkl hl

theorem EF.occurs2134_iff (w : List ℕ) : EggeFishburnFiveLetter.occurs [2, 1, 3, 4] w ↔ EF.Has2134 w := by
  have hr : ([2, 1, 3, 4] : List ℕ).foldr max 0 = 4 := rfl
  constructor
  · rintro ⟨v, hmono, hmem, hsub⟩
    simp only [hr] at hmono
    have e : [2, 1, 3, 4].map v = [v 2, v 1, v 3, v 4] := rfl
    rw [e] at hsub
    obtain ⟨i, j, k, l, hij, hjk, hkl, hl, hi', hj', hk', hl'⟩ := EF.extract4 w _ _ _ _ hsub
    refine ⟨i, j, k, l, hij, hjk, hkl, hl, ?_, ?_, ?_⟩
    · rw [hj', hi']; exact hmono 1 (by omega) (by omega)
    · rw [hi', hk']; exact hmono 2 (by omega) (by omega)
    · rw [hk', hl']; exact hmono 3 (by omega) (by omega)
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hl, h1, h2, h3⟩
    refine ⟨fun r => if r = 1 then w.getD j 0 else if r = 2 then w.getD i 0 else
      if r = 3 then w.getD k 0 else w.getD l 0, ?_, ?_, ?_⟩
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r <;> simp_all
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r
      all_goals (first
        | exact EF.g_mem w i (by omega)
        | exact EF.g_mem w j (by omega)
        | exact EF.g_mem w k (by omega)
        | exact EF.g_mem w l (by omega))
    · have e : [2, 1, 3, 4].map (fun r => if r = 1 then w.getD j 0 else if r = 2 then w.getD i 0 else
          if r = 3 then w.getD k 0 else w.getD l 0)
          = [w.getD i 0, w.getD j 0, w.getD k 0, w.getD l 0] := by simp
      rw [e]
      exact EF.quad_at w i j k l hij hjk hkl hl

theorem EF.nodup_idx_lt (w : List ℕ) (hnd : w.Nodup) (i j : ℕ) (hi : i < w.length) (hj : j < w.length)
    (hlt : w.getD i 0 < w.getD j 0) : i ≠ j := by
  intro h; subst h; omega

theorem EF.fish_pred (w : List ℕ) (hf : EggeFishburnFiveLetter.isFishburn w) (hnd : w.Nodup)
    (i : ℕ) (hi1 : i + 1 < w.length) (hasc : w.getD i 0 < w.getD (i + 1) 0)
    (j : ℕ) (hj : j < w.length) (hpred : w.getD j 0 + 1 = w.getD i 0) : j < i := by
  by_contra hcon
  push Not at hcon
  have hji : j ≠ i := by
    intro h; subst h; omega
  have hji1 : j ≠ i + 1 := by
    intro h; subst h; omega
  have : i + 1 < j := by omega
  exact hf i j this hj ⟨by omega, by omega⟩

theorem EF.one_pos (n : ℕ) (w : List ℕ) (hn : 2 ≤ n) (hp : w.Perm (List.range' 1 n))
    (hf : EggeFishburnFiveLetter.isFishburn w) (h321 : ¬ EF.Has321 w) :
    w.getD 0 0 = 1 ∨ w.getD 1 0 = 1 := by
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts n w hp
  have h1 : 1 ∈ w := (hmem 1).mpr (by omega)
  set p := w.idxOf 1 with hpdef
  have hplt : p < w.length := EF.idx_lt w 1 h1
  have hp1 : w.getD p 0 = 1 := EF.idx_get w 1 h1
  by_cases hc : p ≤ 1
  · interval_cases p
    · left; exact hp1
    · right; exact hp1
  · exfalso
    have hp2 : 2 ≤ p := by omega
    have h0 : 0 < w.length := by omega
    have h1' : 1 < w.length := by omega
    have hx := EF.g_mem w 0 h0
    have hy := EF.g_mem w 1 h1'
    have hx1 := (hmem _).mp hx
    have hy1 := (hmem _).mp hy
    have hxne : w.getD 0 0 ≠ 1 := by
      intro h
      have := EF.idx_unique w hnd 1 0 h0 h
      omega
    have hyne : w.getD 1 0 ≠ 1 := by
      intro h
      have := EF.idx_unique w hnd 1 1 h1' h
      omega
    rcases Nat.lt_or_ge (w.getD 1 0) (w.getD 0 0) with hlt | hge
    · apply h321
      exact ⟨0, 1, p, by omega, by omega, hplt, by omega, by omega⟩
    · have hlt : w.getD 0 0 < w.getD 1 0 := by
        have : w.getD 0 0 ≠ w.getD 1 0 := by
          intro h
          rw [EF.g_eq w 0 h0, EF.g_eq w 1 h1'] at h
          have := hnd.getElem_inj_iff.mp h
          omega
        omega
      have hxm : w.getD 0 0 - 1 ∈ w := (hmem _).mpr (by omega)
      set q := w.idxOf (w.getD 0 0 - 1) with hq
      have hqlt : q < w.length := EF.idx_lt w _ hxm
      have hqv : w.getD q 0 + 1 = w.getD 0 0 := by
        have := EF.idx_get w _ hxm
        have := EF.idx_get w _ hxm; rw [hq]; have hx2 := hx1; omega
      have hqq := EF.fish_pred w hf hnd 0 (by omega) hlt q hqlt hqv
      exact Nat.not_lt_zero q hqq

theorem EF.sorted_eq_range' : ∀ (L : List ℕ) (s : ℕ), L.Pairwise (· < ·) →
    (∀ x, x ∈ L ↔ s ≤ x ∧ x < s + L.length) → L = List.range' s L.length := by
  intro L
  induction L with
  | nil => intro s _ _; rfl
  | cons a L ih =>
    intro s hs hmem
    have ha : a = s := by
      have hain : a ∈ a :: L := by simp
      have := (hmem a).mp hain
      have hle : ∀ x ∈ L, a < x := (List.pairwise_cons.mp hs).1
      have hsin : s ∈ a :: L := (hmem s).mpr (by simp [List.length_cons])
      rcases List.mem_cons.mp hsin with h | h
      · omega
      · have := hle s h
        omega
    subst ha
    have hs' : L.Pairwise (· < ·) := (List.pairwise_cons.mp hs).2
    have hmem' : ∀ x, x ∈ L ↔ a + 1 ≤ x ∧ x < a + 1 + L.length := by
      intro x
      constructor
      · intro hx
        have hx' : x ∈ a :: L := List.mem_cons_of_mem _ hx
        have := (hmem x).mp hx'
        have hlt : a < x := (List.pairwise_cons.mp hs).1 x hx
        simp only [List.length_cons] at this
        omega
      · intro hx
        have hx' : x ∈ a :: L := (hmem x).mpr (by simp only [List.length_cons]; omega)
        rcases List.mem_cons.mp hx' with h | h
        · omega
        · exact h
    have := ih (a + 1) hs' hmem'
    rw [this]
    simp [List.range'_succ]

theorem EF.idx_cmp_aux (w : List ℕ) (hnd : w.Nodup) (x y : ℕ) (hx : x ∈ w) (hy : y ∈ w)
    (i j : ℕ) (hi : i < w.length) (hj : j < w.length)
    (hix : w.getD i 0 = x) (hjy : w.getD j 0 = y) (hij : i < j) : w.idxOf x < w.idxOf y := by
  rw [EF.idx_unique w hnd x i hi hix, EF.idx_unique w hnd y j hj hjy]
  exact hij

theorem EF.range'_get (s l i : ℕ) (hi : i < (List.range' s l).length) : (List.range' s l)[i] = s + i := by
  simp

theorem EF.mem_range'_iff (s l x : ℕ) : x ∈ List.range' s l ↔ s ≤ x ∧ x < s + l := by
  simp [List.mem_range'_1]

theorem EF.g_inj (w : List ℕ) (hnd : w.Nodup) (i j : ℕ) (hi : i < w.length) (hj : j < w.length)
    (h : w.getD i 0 = w.getD j 0) : i = j := by
  rw [EF.g_eq w i hi, EF.g_eq w j hj] at h
  exact hnd.getElem_inj_iff.mp h

theorem EF.idx_of_get (w : List ℕ) (hnd : w.Nodup) (i : ℕ) (hi : i < w.length) :
    w.idxOf (w.getD i 0) = i :=
  EF.idx_unique w hnd _ i hi rfl

theorem EF.idx_lt_idx (w : List ℕ) (hnd : w.Nodup) (i j : ℕ) (hi : i < w.length) (hj : j < w.length)
    (h : i < j) : w.idxOf (w.getD i 0) < w.idxOf (w.getD j 0) := by
  rw [EF.idx_of_get w hnd i hi, EF.idx_of_get w hnd j hj]; exact h

theorem EF.idx_lt_idx_rev (w : List ℕ) (hnd : w.Nodup) (i j : ℕ) (hi : i < w.length) (hj : j < w.length)
    (h : w.idxOf (w.getD i 0) < w.idxOf (w.getD j 0)) : i < j := by
  rw [EF.idx_of_get w hnd i hi, EF.idx_of_get w hnd j hj] at h; exact h

theorem EF.idx_eq_card (w : List ℕ) (hnd : w.Nodup) (x : ℕ) (hx : x ∈ w) :
    w.idxOf x = (w.toFinset.filter (fun y => w.idxOf y < w.idxOf x)).card := by
  classical
  have hcard : (w.toFinset.filter (fun y => w.idxOf y < w.idxOf x)).card =
      ((Finset.range (w.idxOf x)).image (fun i => w.getD i 0)).card := by
    congr 1
    ext y
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hy, hlt⟩
      refine ⟨w.idxOf y, hlt, ?_⟩
      exact EF.idx_get w y hy
    · rintro ⟨i, hi, rfl⟩
      have hix : i < w.length := by
        have := EF.idx_lt w x hx
        omega
      refine ⟨EF.g_mem w i hix, ?_⟩
      rw [EF.idx_of_get w hnd i hix]
      exact hi
  rw [hcard, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have hxl := EF.idx_lt w x hx
  apply EF.g_inj w hnd i j (by omega) (by omega) hij

theorem EF.quint_at (w : List ℕ) (i j k l m : ℕ) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hlm : l < m) (hm : m < w.length) :
    List.Sublist [w.getD i 0, w.getD j 0, w.getD k 0, w.getD l 0, w.getD m 0] w := by
  have h1 : List.Sublist [w.getD i 0, w.getD j 0, w.getD k 0, w.getD l 0] (w.take m) := by
    have ht := EF.quad_at (w.take m) i j k l hij hjk hkl (by rw [List.length_take]; omega)
    have e : ∀ a, a < m → (w.take m).getD a 0 = w.getD a 0 := by
      intro a ha
      rw [EF.g_eq _ a (by rw [List.length_take]; omega), EF.g_eq w a (by omega)]
      simp
    rw [e i (by omega), e j (by omega), e k (by omega), e l (by omega)] at ht
    exact ht
  have h2 : [w.getD i 0, w.getD j 0, w.getD k 0, w.getD l 0, w.getD m 0] =
      [w.getD i 0, w.getD j 0, w.getD k 0, w.getD l 0] ++ [w.getD m 0] := rfl
  rw [h2]
  refine (h1.append (List.Sublist.refl [w.getD m 0])).trans ?_
  have : w.take (m + 1) = w.take m ++ [w.getD m 0] := by
    rw [EF.g_eq w m hm, List.take_concat_get' w m hm]
  rw [← this]
  exact List.take_sublist _ _

theorem EF.extract5 (w : List ℕ) (a b c d e : ℕ) (h : List.Sublist [a, b, c, d, e] w) :
    ∃ i j k l m, i < j ∧ j < k ∧ k < l ∧ l < m ∧ m < w.length ∧
      w.getD i 0 = a ∧ w.getD j 0 = b ∧ w.getD k 0 = c ∧ w.getD l 0 = d ∧ w.getD m 0 = e := by
  obtain ⟨f, hf, hget⟩ := EF.extract [a, b, c, d, e] w h
  have h0 := hget 0 (by simp)
  have h1 := hget 1 (by simp)
  have h2 := hget 2 (by simp)
  have h3 := hget 3 (by simp)
  have h4 := hget 4 (by simp)
  simp at h0 h1 h2 h3 h4
  refine ⟨f 0, f 1, f 2, f 3, f 4, hf (by omega), hf (by omega), hf (by omega), hf (by omega), h4.1, ?_, ?_, ?_, ?_, ?_⟩
  · exact h0.2.symm
  · exact h1.2.symm
  · exact h2.2.symm
  · exact h3.2.symm
  · exact h4.2.symm

def EF.Has14253 (w : List ℕ) : Prop :=
  ∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < w.length ∧
    w.getD a 0 < w.getD c 0 ∧ w.getD c 0 < w.getD e 0 ∧ w.getD e 0 < w.getD b 0 ∧
    w.getD b 0 < w.getD d 0

def EF.Has21354 (w : List ℕ) : Prop :=
  ∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < w.length ∧
    w.getD b 0 < w.getD a 0 ∧ w.getD a 0 < w.getD c 0 ∧ w.getD c 0 < w.getD e 0 ∧
    w.getD e 0 < w.getD d 0

theorem EF.occurs14253_iff (w : List ℕ) : EggeFishburnFiveLetter.occurs [1, 4, 2, 5, 3] w ↔ EF.Has14253 w := by
  have hr : ([1, 4, 2, 5, 3] : List ℕ).foldr max 0 = 5 := rfl
  constructor
  · rintro ⟨v, hmono, hmem, hsub⟩
    simp only [hr] at hmono
    have e : [1, 4, 2, 5, 3].map v = [v 1, v 4, v 2, v 5, v 3] := rfl
    rw [e] at hsub
    obtain ⟨a, b, c, d, f, hab, hbc, hcd, hdf, hf, ha', hb', hc', hd', hf'⟩ := EF.extract5 w _ _ _ _ _ hsub
    refine ⟨a, b, c, d, f, hab, hbc, hcd, hdf, hf, ?_, ?_, ?_, ?_⟩
    · rw [ha', hc']; exact hmono 1 (by omega) (by omega)
    · rw [hc', hf']; exact hmono 2 (by omega) (by omega)
    · rw [hf', hb']; exact hmono 3 (by omega) (by omega)
    · rw [hb', hd']; exact hmono 4 (by omega) (by omega)
  · rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, he, h1, h2, h3, h4⟩
    refine ⟨fun r => if r = 1 then w.getD a 0 else if r = 2 then w.getD c 0 else
      if r = 3 then w.getD e 0 else if r = 4 then w.getD b 0 else w.getD d 0, ?_, ?_, ?_⟩
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r <;> simp_all
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r
      all_goals (first
        | exact EF.g_mem w a (by omega)
        | exact EF.g_mem w b (by omega)
        | exact EF.g_mem w c (by omega)
        | exact EF.g_mem w d (by omega)
        | exact EF.g_mem w e (by omega))
    · have e' : [1, 4, 2, 5, 3].map (fun r => if r = 1 then w.getD a 0 else if r = 2 then w.getD c 0 else
          if r = 3 then w.getD e 0 else if r = 4 then w.getD b 0 else w.getD d 0)
          = [w.getD a 0, w.getD b 0, w.getD c 0, w.getD d 0, w.getD e 0] := by simp
      rw [e']
      exact EF.quint_at w a b c d e hab hbc hcd hde he

theorem EF.occurs21354_iff (w : List ℕ) : EggeFishburnFiveLetter.occurs [2, 1, 3, 5, 4] w ↔ EF.Has21354 w := by
  have hr : ([2, 1, 3, 5, 4] : List ℕ).foldr max 0 = 5 := rfl
  constructor
  · rintro ⟨v, hmono, hmem, hsub⟩
    simp only [hr] at hmono
    have e : [2, 1, 3, 5, 4].map v = [v 2, v 1, v 3, v 5, v 4] := rfl
    rw [e] at hsub
    obtain ⟨a, b, c, d, f, hab, hbc, hcd, hdf, hf, ha', hb', hc', hd', hf'⟩ := EF.extract5 w _ _ _ _ _ hsub
    refine ⟨a, b, c, d, f, hab, hbc, hcd, hdf, hf, ?_, ?_, ?_, ?_⟩
    · rw [hb', ha']; exact hmono 1 (by omega) (by omega)
    · rw [ha', hc']; exact hmono 2 (by omega) (by omega)
    · rw [hc', hf']; exact hmono 3 (by omega) (by omega)
    · rw [hf', hd']; exact hmono 4 (by omega) (by omega)
  · rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, he, h1, h2, h3, h4⟩
    refine ⟨fun r => if r = 1 then w.getD b 0 else if r = 2 then w.getD a 0 else
      if r = 3 then w.getD c 0 else if r = 4 then w.getD e 0 else w.getD d 0, ?_, ?_, ?_⟩
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r <;> simp_all
    · intro r hr1 hr2
      simp only [hr] at hr2
      interval_cases r
      all_goals (first
        | exact EF.g_mem w a (by omega)
        | exact EF.g_mem w b (by omega)
        | exact EF.g_mem w c (by omega)
        | exact EF.g_mem w d (by omega)
        | exact EF.g_mem w e (by omega))
    · have e' : [2, 1, 3, 5, 4].map (fun r => if r = 1 then w.getD b 0 else if r = 2 then w.getD a 0 else
          if r = 3 then w.getD c 0 else if r = 4 then w.getD e 0 else w.getD d 0)
          = [w.getD a 0, w.getD b 0, w.getD c 0, w.getD d 0, w.getD e 0] := by simp
      rw [e']
      exact EF.quint_at w a b c d e hab hbc hcd hde he

def EF.Good (n : ℕ) (w : List ℕ) : Prop :=
  w.Perm (List.range' 1 n) ∧ EggeFishburnFiveLetter.isFishburn w ∧ ¬ EF.Has321 w

def EF.Pos (w : List ℕ) (x : ℕ) : ℕ := w.idxOf x

def EF.IsL (w : List ℕ) (x : ℕ) : Prop := ∀ y ∈ w, EF.Pos w y < EF.Pos w x → y < x

theorem EF.pos_lt (w : List ℕ) (x : ℕ) (hx : x ∈ w) : EF.Pos w x < w.length := EF.idx_lt w x hx
theorem EF.pos_get (w : List ℕ) (x : ℕ) (hx : x ∈ w) : w.getD (EF.Pos w x) 0 = x := EF.idx_get w x hx
theorem EF.pos_of_get (w : List ℕ) (hnd : w.Nodup) (i : ℕ) (hi : i < w.length) :
    EF.Pos w (w.getD i 0) = i := EF.idx_of_get w hnd i hi

theorem EF.pos_inj (w : List ℕ) (x y : ℕ) (hx : x ∈ w) (hy : y ∈ w) (h : EF.Pos w x = EF.Pos w y) : x = y := by
  have := EF.pos_get w x hx
  have := EF.pos_get w y hy
  rw [← EF.pos_get w x hx, ← EF.pos_get w y hy, h]

theorem EF.pos_lt_pos (w : List ℕ) (hnd : w.Nodup) (i j : ℕ) (hi : i < w.length) (hj : j < w.length)
    (h : i < j) : EF.Pos w (w.getD i 0) < EF.Pos w (w.getD j 0) := EF.idx_lt_idx w hnd i j hi hj h

theorem EF.before_iff (w : List ℕ) (hnd : w.Nodup) (i : ℕ) (hi : i < w.length) (y : ℕ) (hy : y ∈ w) :
    EF.Pos w y < i ↔ EF.Pos w y < EF.Pos w (w.getD i 0) := by
  rw [EF.pos_of_get w hnd i hi]

theorem EF.lrm_first (w : List ℕ) (hnd : w.Nodup) (h0 : 0 < w.length) : EF.IsL w (w.getD 0 0) := by
  intro y hy hlt
  have : EF.Pos w (w.getD 0 0) = 0 := EF.idx_of_get w hnd 0 h0
  omega

theorem EF.lrm_top (n : ℕ) (w : List ℕ) (hn1 : 1 ≤ n) (hp : w.Perm (List.range' 1 n)) : EF.IsL w n := by
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts n w hp
  intro y hy _
  have := (hmem y).mp hy
  have hn : n ∈ w := (hmem n).mpr (by
    omega)
  have hy' := (hmem y).mp hy
  by_contra hcon
  push Not at hcon

  have : y = n := by omega
  subst this
  omega

theorem EF.descent_lrm (w : List ℕ) (hnd : w.Nodup) (h321 : ¬ EF.Has321 w)
    (i j : ℕ) (hij : i < j) (hj : j < w.length) (hd : w.getD j 0 < w.getD i 0) :
    EF.IsL w (w.getD i 0) := by
  intro y hy hlt
  by_contra hcon
  push Not at hcon
  have hi : i < w.length := by omega
  have hyi : EF.Pos w y < i := by
    rw [EF.pos_of_get w hnd i hi] at hlt; exact hlt
  apply h321
  refine ⟨EF.Pos w y, i, j, hyi, hij, hj, hd, ?_⟩
  rw [EF.pos_get w y hy]
  have hne : y ≠ w.getD i 0 := by
    intro h; subst h; omega
  omega

theorem EF.nonlrm_increasing (w : List ℕ) (hnd : w.Nodup) (h321 : ¬ EF.Has321 w)
    (x y : ℕ) (hx : x ∈ w) (hy : y ∈ w) (hnl : ¬ EF.IsL w x)
    (hpos : EF.Pos w x < EF.Pos w y) : x < y := by
  by_contra hcon
  push Not at hcon
  have hne : x ≠ y := by
    intro h; subst h; omega
  have hyx : y < x := by omega
  have hxi := EF.pos_lt w x hx
  have hyi := EF.pos_lt w y hy
  apply hnl
  have := EF.descent_lrm w hnd h321 (EF.Pos w x) (EF.Pos w y) hpos hyi (by
    rw [EF.pos_get w y hy, EF.pos_get w x hx]; exact hyx)
  rwa [EF.pos_get w x hx] at this

theorem EF.not_lrm_witness (w : List ℕ) (x : ℕ) (h : ¬ EF.IsL w x) :
    ∃ y ∈ w, EF.Pos w y < EF.Pos w x ∧ x ≤ y := by
  unfold EF.IsL at h
  push Not at h
  obtain ⟨y, hy, hlt, hle⟩ := h
  exact ⟨y, hy, hlt, hle⟩

theorem EF.lrm_of_pos_zero (w : List ℕ) (hnd : w.Nodup) (x : ℕ) (hx : x ∈ w) (h : EF.Pos w x = 0) :
    EF.IsL w x := by
  intro y hy hlt
  omega

theorem EF.nonlrm_leftmax (n : ℕ) (w : List ℕ) (hp : w.Perm (List.range' 1 n))
    (x : ℕ) (hx : x ∈ w) (hnl : ¬ EF.IsL w x) :
    ∃ c ∈ w, EF.IsL w c ∧ x < c ∧ EF.Pos w c < EF.Pos w x ∧
      (∀ y ∈ w, EF.Pos w y < EF.Pos w x → y ≤ c) := by
  classical
  let S := w.toFinset.filter (fun y => EF.Pos w y < EF.Pos w x)
  have hSne : S.Nonempty := by
    obtain ⟨y, hy, hlt, hle⟩ := EF.not_lrm_witness w x hnl
    refine ⟨y, ?_⟩
    simp only [S, Finset.mem_filter, List.mem_toFinset]
    exact ⟨hy, hlt⟩
  obtain ⟨c, hcS, hcmax⟩ := S.exists_max_image id hSne
  simp only [S, Finset.mem_filter, List.mem_toFinset] at hcS
  obtain ⟨hcw, hcpos⟩ := hcS
  have hmax : ∀ y ∈ w, EF.Pos w y < EF.Pos w x → y ≤ c := by
    intro y hy hlt
    have : y ∈ S := by
      simp only [S, Finset.mem_filter, List.mem_toFinset]
      exact ⟨hy, hlt⟩
    have := hcmax y this
    simpa using this
  refine ⟨c, hcw, ?_, ?_, hcpos, hmax⟩
  · intro y hy hlt
    have := hmax y hy (by omega)
    have hne : y ≠ c := fun h => by subst h; omega
    omega
  · obtain ⟨y, hy, hlt, hle⟩ := EF.not_lrm_witness w x hnl
    have := hmax y hy hlt
    have hne : c ≠ x := fun h => by subst h; omega
    omega

def EF.AvA (n : ℕ) : Set (List ℕ) :=
  {p | EF.Good n p ∧ ¬ EF.Has14253 p}

def EF.AvB (n : ℕ) : Set (List ℕ) :=
  {p | EF.Good n p ∧ ¬ EF.Has21354 p}

theorem EF.avoidersA_eq (n : ℕ) :
    EggeFishburnFiveLetter.avoiders n [[3, 2, 1], [1, 4, 2, 5, 3]] = EF.AvA n := by
  ext p
  simp only [EggeFishburnFiveLetter.avoiders, EF.AvA, EF.Good, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hp, hf, h⟩
    exact ⟨⟨hp, hf, fun hc => h [3,2,1] (by simp) ((EF.occurs321_iff p).mpr hc)⟩,
      fun hc => h [1,4,2,5,3] (by simp) ((EF.occurs14253_iff p).mpr hc)⟩
  · rintro ⟨⟨hp, hf, h321⟩, hA⟩
    refine ⟨hp, hf, ?_⟩
    intro pat hpat
    simp at hpat
    rcases hpat with rfl | rfl
    · exact fun hc => h321 ((EF.occurs321_iff p).mp hc)
    · exact fun hc => hA ((EF.occurs14253_iff p).mp hc)

theorem EF.avoidersB_eq (n : ℕ) :
    EggeFishburnFiveLetter.avoiders n [[3, 2, 1], [2, 1, 3, 5, 4]] = EF.AvB n := by
  ext p
  simp only [EggeFishburnFiveLetter.avoiders, EF.AvB, EF.Good, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hp, hf, h⟩
    exact ⟨⟨hp, hf, fun hc => h [3,2,1] (by simp) ((EF.occurs321_iff p).mpr hc)⟩,
      fun hc => h [2,1,3,5,4] (by simp) ((EF.occurs21354_iff p).mpr hc)⟩
  · rintro ⟨⟨hp, hf, h321⟩, hB⟩
    refine ⟨hp, hf, ?_⟩
    intro pat hpat
    simp at hpat
    rcases hpat with rfl | rfl
    · exact fun hc => h321 ((EF.occurs321_iff p).mp hc)
    · exact fun hc => hB ((EF.occurs21354_iff p).mp hc)

theorem EF.getD_append_left (l r : List ℕ) (i : ℕ) (hi : i < l.length) :
    (l ++ r).getD i 0 = l.getD i 0 := by
  rw [EF.g_eq _ i (by simp; omega), EF.g_eq _ i hi]
  simp [List.getElem_append_left hi]

theorem EF.getD_append_right (l r : List ℕ) (i : ℕ) (hi : l.length ≤ i) (hi2 : i < (l ++ r).length) :
    (l ++ r).getD i 0 = r.getD (i - l.length) 0 := by
  rw [EF.g_eq _ i hi2, EF.g_eq _ _ (by simp at hi2; omega)]
  simp [List.getElem_append_right hi]

theorem EF.dropLast_getD (w : List ℕ) (i : ℕ) (hi : i < w.dropLast.length) :
    w.dropLast.getD i 0 = w.getD i 0 := by
  have hw : w = w.dropLast ++ [w.getLast (by intro h; subst h; simp at hi)] :=
    (List.dropLast_append_getLast _).symm
  conv_rhs => rw [hw]
  exact (EF.getD_append_left _ _ i hi).symm

theorem EF.append_top_perm (n : ℕ) (w : List ℕ) (hp : w.Perm (List.range' 1 n)) :
    (w ++ [n + 1]).Perm (List.range' 1 (n + 1)) := by
  have : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
    simp [List.range'_concat]; omega
  rw [this]
  exact hp.append (List.Perm.refl _)

theorem EF.perm_set_finite (n : ℕ) : {w : List ℕ | w.Perm (List.range' 1 n)}.Finite := by
  refine Set.Finite.subset (List.permutations (List.range' 1 n)).finite_toSet ?_
  intro w hw
  simp only [Set.mem_setOf_eq] at hw
  exact List.mem_permutations.mpr hw

theorem EF.AvA_finite (n : ℕ) : (EF.AvA n).Finite :=
  (EF.perm_set_finite n).subset (fun _ hw => hw.1.1)

theorem EF.AvB_finite (n : ℕ) : (EF.AvB n).Finite :=
  (EF.perm_set_finite n).subset (fun _ hw => hw.1.1)

theorem EF.ncard_bij {α β : Type*} (s : Set α) (t : Set β) (hs : s.Finite)
    (f : α → β) (g : β → α)
    (hf : ∀ a ∈ s, f a ∈ t) (hg : ∀ b ∈ t, g b ∈ s)
    (hfg : ∀ a ∈ s, g (f a) = a) (hgf : ∀ b ∈ t, f (g b) = b) :
    s.ncard = t.ncard := by
  refine Set.ncard_congr (fun a _ => f a) ?_ ?_ ?_
  · intro a ha; exact hf a ha
  · intro a1 a2 ha1 ha2 h
    have := congrArg g h
    rwa [hfg a1 ha1, hfg a2 ha2] at this
  · intro b hb; exact ⟨g b, hg b hb, hgf b hb⟩

theorem EF.ncard_split {α : Type*} (s : Set α) (p : α → Prop) (hs : s.Finite) :
    s.ncard = {x ∈ s | p x}.ncard + {x ∈ s | ¬ p x}.ncard := by
  have h1 : {x ∈ s | p x}.Finite := hs.subset (fun _ hx => hx.1)
  have h2 : {x ∈ s | ¬ p x}.Finite := hs.subset (fun _ hx => hx.1)
  have hdisj : Disjoint {x ∈ s | p x} {x ∈ s | ¬ p x} := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx2.2 hx1.2
  have hunion : {x ∈ s | p x} ∪ {x ∈ s | ¬ p x} = s := by
    ext x
    simp only [Set.mem_union, Set.mem_setOf_eq]
    tauto
  conv_lhs => rw [← hunion]
  exact Set.ncard_union_eq hdisj h1 h2

theorem EF.append_top_good (n : ℕ) (u : List ℕ) (hu : EF.Good n u) :
    EF.Good (n + 1) (u ++ [n + 1]) := by
  obtain ⟨hp, hf, h321⟩ := hu
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts n u hp
  refine ⟨EF.append_top_perm n u hp, ?_, ?_⟩
  · intro i j hij hj hbad
    have hj' : j < n + 1 := by simp [hlen] at hj; omega
    by_cases hjn : j < n
    · have h1 := EF.getD_append_left u [n+1] i (by omega)
      have h2 := EF.getD_append_left u [n+1] j (by omega)
      have h3 := EF.getD_append_left u [n+1] (i+1) (by omega)
      rw [h1, h2, h3] at hbad
      exact hf i j hij (by omega) hbad
    · have hjeq : j = n := by omega
      have hgj : (u ++ [n+1]).getD j 0 = n + 1 := by
        rw [hjeq, EF.getD_append_right u [n+1] n (by omega) (by simp [hlen])]
        simp [hlen]
      have hgi : (u ++ [n+1]).getD i 0 = u.getD i 0 :=
        EF.getD_append_left u [n+1] i (by omega)
      have hmemi := (hmem (u.getD i 0)).mp (EF.g_mem u i (by omega))
      omega
  · rintro ⟨a, b, c, hab, hbc, hc, h1, h2⟩
    have hc' : c < n + 1 := by simp [hlen] at hc; omega
    by_cases hcn : c < n
    · rw [EF.getD_append_left u [n+1] c (by omega), EF.getD_append_left u [n+1] b (by omega)] at h1
      rw [EF.getD_append_left u [n+1] b (by omega), EF.getD_append_left u [n+1] a (by omega)] at h2
      exact h321 ⟨a, b, c, hab, hbc, by omega, h1, h2⟩
    · have hceq : c = n := by omega
      have hgc : (u ++ [n+1]).getD c 0 = n + 1 := by
        rw [hceq, EF.getD_append_right u [n+1] n (by omega) (by simp [hlen])]
        simp [hlen]
      have hgb : (u ++ [n+1]).getD b 0 = u.getD b 0 :=
        EF.getD_append_left u [n+1] b (by omega)
      have hmemb := (hmem (u.getD b 0)).mp (EF.g_mem u b (by omega))
      omega

theorem EF.append_top_no14253 (n : ℕ) (u : List ℕ) (hp : u.Perm (List.range' 1 n))
    (hA : ¬ EF.Has14253 u) : ¬ EF.Has14253 (u ++ [n + 1]) := by
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts n u hp
  rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, he, h1, h2, h3, h4⟩
  have he' : e < n + 1 := by simp [hlen] at he; omega
  by_cases hen : e < n
  · rw [EF.getD_append_left u [n+1] a (by omega), EF.getD_append_left u [n+1] c (by omega)] at h1
    rw [EF.getD_append_left u [n+1] c (by omega), EF.getD_append_left u [n+1] e (by omega)] at h2
    rw [EF.getD_append_left u [n+1] e (by omega), EF.getD_append_left u [n+1] b (by omega)] at h3
    rw [EF.getD_append_left u [n+1] b (by omega), EF.getD_append_left u [n+1] d (by omega)] at h4
    exact hA ⟨a, b, c, d, e, hab, hbc, hcd, hde, by omega, h1, h2, h3, h4⟩
  · have heeq : e = n := by omega
    have hge : (u ++ [n+1]).getD e 0 = n + 1 := by
      rw [heeq, EF.getD_append_right u [n+1] n (by omega) (by simp [hlen])]; simp [hlen]
    have hgb : (u ++ [n+1]).getD b 0 = u.getD b 0 :=
      EF.getD_append_left u [n+1] b (by omega)
    have hmemb := (hmem (u.getD b 0)).mp (EF.g_mem u b (by omega))
    omega

theorem EF.append_top_no21354 (n : ℕ) (u : List ℕ) (hp : u.Perm (List.range' 1 n))
    (hB : ¬ EF.Has21354 u) : ¬ EF.Has21354 (u ++ [n + 1]) := by
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts n u hp
  rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, he, h1, h2, h3, h4⟩
  have he' : e < n + 1 := by simp [hlen] at he; omega
  by_cases hen : e < n
  · rw [EF.getD_append_left u [n+1] b (by omega), EF.getD_append_left u [n+1] a (by omega)] at h1
    rw [EF.getD_append_left u [n+1] a (by omega), EF.getD_append_left u [n+1] c (by omega)] at h2
    rw [EF.getD_append_left u [n+1] c (by omega), EF.getD_append_left u [n+1] e (by omega)] at h3
    rw [EF.getD_append_left u [n+1] e (by omega), EF.getD_append_left u [n+1] d (by omega)] at h4
    exact hB ⟨a, b, c, d, e, hab, hbc, hcd, hde, by omega, h1, h2, h3, h4⟩
  · have heeq : e = n := by omega
    have hge : (u ++ [n+1]).getD e 0 = n + 1 := by
      rw [heeq, EF.getD_append_right u [n+1] n (by omega) (by simp [hlen])]; simp [hlen]
    have hgd : (u ++ [n+1]).getD d 0 = u.getD d 0 :=
      EF.getD_append_left u [n+1] d (by omega)
    have hmemd := (hmem (u.getD d 0)).mp (EF.g_mem u d (by omega))
    omega

theorem EF.dropLast_top_good (n : ℕ) (w : List ℕ) (hw : EF.Good (n + 1) w)
    (hlast : w.getD n 0 = n + 1) : EF.Good n w.dropLast := by
  obtain ⟨hp, hf, h321⟩ := hw
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts (n + 1) w hp
  have hwne : w ≠ [] := by intro h; subst h; simp at hlen
  have hgl : w.getLast hwne = n + 1 := by
    rw [List.getLast_eq_getElem]
    have := EF.g_eq w n (by omega)
    simpa [hlen] using this.symm.trans hlast
  have heq : w = w.dropLast ++ [n + 1] := by
    rw [← hgl]; exact (List.dropLast_append_getLast hwne).symm
  have hdlen : w.dropLast.length = n := by simp [hlen]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (w.dropLast ++ [n + 1]).Perm (List.range' 1 n ++ [n + 1]) := by
      rw [← heq]
      have : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
        simp [List.range'_concat]; omega
      rwa [← this]
    exact (List.perm_append_right_iff [n + 1]).mp h1
  · intro i j hij hj hbad
    rw [EF.dropLast_getD w i (by omega),
        EF.dropLast_getD w j (by omega),
        EF.dropLast_getD w (i + 1) (by omega)] at hbad
    exact hf i j hij (by omega) hbad
  · rintro ⟨a, b, c, hab, hbc, hc, h1, h2⟩
    rw [EF.dropLast_getD w c (by omega), EF.dropLast_getD w b (by omega)] at h1
    rw [EF.dropLast_getD w b (by omega), EF.dropLast_getD w a (by omega)] at h2
    exact h321 ⟨a, b, c, hab, hbc, by omega, h1, h2⟩

theorem EF.dropLast_no14253 (w : List ℕ) (hA : ¬ EF.Has14253 w) :
    ¬ EF.Has14253 w.dropLast := by
  rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, he, h1, h2, h3, h4⟩
  rw [EF.dropLast_getD w a (by omega), EF.dropLast_getD w c (by omega)] at h1
  rw [EF.dropLast_getD w c (by omega), EF.dropLast_getD w e (by omega)] at h2
  rw [EF.dropLast_getD w e (by omega), EF.dropLast_getD w b (by omega)] at h3
  rw [EF.dropLast_getD w b (by omega), EF.dropLast_getD w d (by omega)] at h4
  exact hA ⟨a, b, c, d, e, hab, hbc, hcd, hde, by simp at he; omega, h1, h2, h3, h4⟩

theorem EF.dropLast_no21354 (w : List ℕ) (hB : ¬ EF.Has21354 w) :
    ¬ EF.Has21354 w.dropLast := by
  rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, he, h1, h2, h3, h4⟩
  rw [EF.dropLast_getD w b (by omega), EF.dropLast_getD w a (by omega)] at h1
  rw [EF.dropLast_getD w a (by omega), EF.dropLast_getD w c (by omega)] at h2
  rw [EF.dropLast_getD w c (by omega), EF.dropLast_getD w e (by omega)] at h3
  rw [EF.dropLast_getD w e (by omega), EF.dropLast_getD w d (by omega)] at h4
  exact hB ⟨a, b, c, d, e, hab, hbc, hcd, hde, by simp at he; omega, h1, h2, h3, h4⟩

theorem EF.AvA_end_top_ncard (n : ℕ) :
    {w ∈ EF.AvA (n + 1) | w.getD n 0 = n + 1}.ncard = (EF.AvA n).ncard := by
  symm
  refine EF.ncard_bij (EF.AvA n) {w ∈ EF.AvA (n + 1) | w.getD n 0 = n + 1} (EF.AvA_finite n)
    (fun u => u ++ [n + 1]) List.dropLast ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hlen, _, _⟩ := EF.perm_facts n u hu.1.1
    refine ⟨⟨EF.append_top_good n u hu.1, EF.append_top_no14253 n u hu.1.1 hu.2⟩, ?_⟩
    rw [EF.getD_append_right u [n + 1] n (by omega) (by simp [hlen])]
    simp [hlen]
  · intro w hw
    exact ⟨EF.dropLast_top_good n w hw.1.1 hw.2, EF.dropLast_no14253 w hw.1.2⟩
  · intro u _
    exact List.dropLast_concat
  · intro w hw
    obtain ⟨hlen, _, _⟩ := EF.perm_facts (n + 1) w hw.1.1.1
    have hwne : w ≠ [] := by intro h; subst h; simp at hlen
    have hgl : w.getLast hwne = n + 1 := by
      rw [List.getLast_eq_getElem]
      have := EF.g_eq w n (by omega)
      simpa [hlen] using this.symm.trans hw.2
    rw [← hgl]
    exact List.dropLast_append_getLast hwne

def EF.raiseTop (n : ℕ) (u : List ℕ) : List ℕ :=
  u.map (fun x => if x = n then n + 1 else x) ++ [n]

def EF.lowerTop (n : ℕ) (w : List ℕ) : List ℕ :=
  w.dropLast.map (fun x => if x = n + 1 then n else x)

theorem EF.raiseTop_getD_lt (n : ℕ) (u : List ℕ) (i : ℕ) (hi : i < u.length) :
    (EF.raiseTop n u).getD i 0 = if u.getD i 0 = n then n + 1 else u.getD i 0 := by
  unfold EF.raiseTop
  rw [EF.getD_append_left _ _ i (by simp; omega)]
  rw [EF.g_eq _ i (by simp; omega), EF.g_eq u i hi]
  simp

theorem EF.raiseTop_getD_last (n : ℕ) (u : List ℕ) (hlen : u.length = n) :
    (EF.raiseTop n u).getD n 0 = n := by
  unfold EF.raiseTop
  rw [EF.getD_append_right _ _ n (by simp [hlen]) (by simp [hlen])]
  simp [hlen]

theorem EF.lowerTop_getD (n : ℕ) (w : List ℕ) (i : ℕ) (hi : i < w.dropLast.length) :
    (EF.lowerTop n w).getD i 0 = if w.getD i 0 = n + 1 then n else w.getD i 0 := by
  unfold EF.lowerTop
  rw [EF.g_eq _ i (by rw [List.length_map]; exact hi), List.getElem_map]
  rw [← EF.g_eq w.dropLast i hi, EF.dropLast_getD w i hi]

theorem EF.raiseTop_perm (n : ℕ) (hn : 1 ≤ n) (u : List ℕ) (hp : u.Perm (List.range' 1 n)) :
    (EF.raiseTop n u).Perm (List.range' 1 (n + 1)) := by
  unfold EF.raiseTop
  have hr1 : List.range' 1 n = List.range' 1 (n - 1) ++ [n] := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    simp [List.range'_concat]; omega
  have hr2 : List.range' 1 (n + 1) = List.range' 1 (n - 1) ++ [n, n + 1] := by
    conv_lhs => rw [show n + 1 = (n - 1) + 1 + 1 by omega]
    simp [List.range'_concat, List.append_assoc]; omega
  have hmap : (List.range' 1 (n - 1)).map (fun x => if x = n then n + 1 else x) = List.range' 1 (n - 1) := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x hx
    rw [EF.mem_range'_iff] at hx
    (try simp only [id_eq]); split_ifs <;> omega
  have h1 : (u.map (fun x => if x = n then n + 1 else x)).Perm (List.range' 1 (n - 1) ++ [n + 1]) := by
    have := hp.map (fun x => if x = n then n + 1 else x)
    rw [hr1, List.map_append, hmap] at this
    simpa using this
  have h2 : (u.map (fun x => if x = n then n + 1 else x) ++ [n]).Perm ((List.range' 1 (n - 1) ++ [n + 1]) ++ [n]) :=
    h1.append (List.Perm.refl [n])
  rw [hr2]
  refine h2.trans ?_
  rw [List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.swap n (n + 1) [])

theorem EF.raiseTop_good (n : ℕ) (hn : 1 ≤ n) (u : List ℕ) (hu : EF.Good n u) :
    EF.Good (n + 1) (EF.raiseTop n u) := by
  obtain ⟨hp, hf, h321⟩ := hu
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts n u hp
  have hlen' : (EF.raiseTop n u).length = n + 1 := by simp [EF.raiseTop, hlen]
  refine ⟨EF.raiseTop_perm n hn u hp, ?_, ?_⟩
  · intro i j hij hj hbad
    rw [hlen'] at hj
    by_cases hjn : j < n
    · have hi : i < n := by omega
      have hi1 : i + 1 < n := by omega
      have hgi := EF.raiseTop_getD_lt n u i (by omega)
      have hgi1 := EF.raiseTop_getD_lt n u (i + 1) (by omega)
      have hgj := EF.raiseTop_getD_lt n u j (by omega)
      have hmi := (hmem (u.getD i 0)).mp (EF.g_mem u i (by omega))
      have hmi1 := (hmem (u.getD (i + 1) 0)).mp (EF.g_mem u (i + 1) (by omega))
      have hmj := (hmem (u.getD j 0)).mp (EF.g_mem u j (by omega))
      rw [hgi, hgi1, hgj] at hbad
      split_ifs at hbad <;> try omega
      all_goals exact hf i j hij (by omega) (by omega)
    · have hjeq : j = n := by omega
      have hgj : (EF.raiseTop n u).getD j 0 = n := by rw [hjeq]; exact EF.raiseTop_getD_last n u hlen
      have hgi1 : (EF.raiseTop n u).getD (i + 1) 0 ≤ n + 1 := by
        have := EF.raiseTop_getD_lt n u (i + 1) (by omega)
        have hmi1 := (hmem (u.getD (i + 1) 0)).mp (EF.g_mem u (i + 1) (by omega))
        rw [this]; (try simp only [id_eq]); split_ifs <;> omega
      omega
  · rintro ⟨a, b, c, hab, hbc, hc, h1, h2⟩
    rw [hlen'] at hc
    by_cases hcn : c < n
    · have hga := EF.raiseTop_getD_lt n u a (by omega)
      have hgb := EF.raiseTop_getD_lt n u b (by omega)
      have hgc := EF.raiseTop_getD_lt n u c (by omega)
      have hma := (hmem (u.getD a 0)).mp (EF.g_mem u a (by omega))
      have hmb := (hmem (u.getD b 0)).mp (EF.g_mem u b (by omega))
      have hmc := (hmem (u.getD c 0)).mp (EF.g_mem u c (by omega))
      rw [hgc, hgb] at h1
      rw [hgb, hga] at h2
      apply h321
      refine ⟨a, b, c, hab, hbc, by omega, ?_, ?_⟩
      · split_ifs at h1 <;> omega
      · split_ifs at h2 <;> omega
    · have hceq : c = n := by omega
      have hgc : (EF.raiseTop n u).getD c 0 = n := by rw [hceq]; exact EF.raiseTop_getD_last n u hlen
      have hga : (EF.raiseTop n u).getD a 0 ≤ n + 1 := by
        have := EF.raiseTop_getD_lt n u a (by omega)
        have hma := (hmem (u.getD a 0)).mp (EF.g_mem u a (by omega))
        rw [this]; (try simp only [id_eq]); split_ifs <;> omega
      omega

theorem EF.raiseTop_no14253 (n : ℕ) (u : List ℕ) (hp : u.Perm (List.range' 1 n))
    (hA : ¬ EF.Has14253 u) : ¬ EF.Has14253 (EF.raiseTop n u) := by
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts n u hp
  have hlen' : (EF.raiseTop n u).length = n + 1 := by simp [EF.raiseTop, hlen]
  rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, he, h1, h2, h3, h4⟩
  rw [hlen'] at he
  by_cases hen : e < n
  · have hga := EF.raiseTop_getD_lt n u a (by omega)
    have hgb := EF.raiseTop_getD_lt n u b (by omega)
    have hgc := EF.raiseTop_getD_lt n u c (by omega)
    have hgd := EF.raiseTop_getD_lt n u d (by omega)
    have hge := EF.raiseTop_getD_lt n u e (by omega)
    have hma := (hmem (u.getD a 0)).mp (EF.g_mem u a (by omega))
    have hmb := (hmem (u.getD b 0)).mp (EF.g_mem u b (by omega))
    have hmc := (hmem (u.getD c 0)).mp (EF.g_mem u c (by omega))
    have hmd := (hmem (u.getD d 0)).mp (EF.g_mem u d (by omega))
    have hme := (hmem (u.getD e 0)).mp (EF.g_mem u e (by omega))
    rw [hga, hgc] at h1; rw [hgc, hge] at h2; rw [hge, hgb] at h3; rw [hgb, hgd] at h4
    apply hA
    refine ⟨a, b, c, d, e, hab, hbc, hcd, hde, by omega, ?_, ?_, ?_, ?_⟩
    · split_ifs at h1 <;> omega
    · split_ifs at h2 <;> omega
    · split_ifs at h3 <;> omega
    · split_ifs at h4 <;> omega
  · have heeq : e = n := by omega
    have hge : (EF.raiseTop n u).getD e 0 = n := by rw [heeq]; exact EF.raiseTop_getD_last n u hlen
    have hgd : (EF.raiseTop n u).getD d 0 ≤ n + 1 := by
      have := EF.raiseTop_getD_lt n u d (by omega)
      have hmd := (hmem (u.getD d 0)).mp (EF.g_mem u d (by omega))
      rw [this]; (try simp only [id_eq]); split_ifs <;> omega
    omega

theorem EF.lowerTop_good (n : ℕ) (hn : 1 ≤ n) (w : List ℕ) (hw : EF.Good (n + 1) w)
    (hlast : w.getD n 0 = n) : EF.Good n (EF.lowerTop n w) := by
  obtain ⟨hp, hf, h321⟩ := hw
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts (n + 1) w hp
  have hwne : w ≠ [] := by intro h; subst h; simp at hlen
  have hgl : w.getLast hwne = n := by
    rw [List.getLast_eq_getElem]
    have := EF.g_eq w n (by omega)
    simpa [hlen] using this.symm.trans hlast
  have heq : w = w.dropLast ++ [n] := by
    rw [← hgl]; exact (List.dropLast_append_getLast hwne).symm
  have hdlen : w.dropLast.length = n := by simp [hlen]
  have hne_n : ∀ i < n, w.getD i 0 ≠ n := by
    intro i hi h
    have := EF.g_inj w hnd i n (by omega) (by omega) (h.trans hlast.symm)
    omega
  refine ⟨?_, ?_, ?_⟩
  · have hr1 : List.range' 1 n = List.range' 1 (n - 1) ++ [n] := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      simp [List.range'_concat]; omega
    have hperm_dl : w.dropLast.Perm (List.range' 1 (n - 1) ++ [n + 1]) := by
      have hp1 : (w.dropLast ++ [n]).Perm ((List.range' 1 (n - 1) ++ [n + 1]) ++ [n]) := by
        rw [← heq]
        refine hp.trans ?_
        have hcat : List.range' 1 (n + 1) = List.range' 1 (n - 1) ++ [n, n + 1] := by
          conv_lhs => rw [show n + 1 = (n - 1) + 1 + 1 by omega]
          simp [List.range'_concat, List.append_assoc]; omega
        rw [hcat, List.append_assoc]
        exact List.Perm.append_left _ (List.Perm.swap (n + 1) n [])
      exact (List.perm_append_right_iff [n]).mp hp1
    have hmap : (List.range' 1 (n - 1)).map (fun x => if x = n + 1 then n else x) = List.range' 1 (n - 1) := by
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro x hx
      rw [EF.mem_range'_iff] at hx
      (try simp only [id_eq]); split_ifs <;> omega
    have h2 := hperm_dl.map (fun x => if x = n + 1 then n else x)
    rw [List.map_append, hmap] at h2
    rw [hr1]
    simpa [EF.lowerTop] using h2
  · intro i j hij hj hbad
    have hj' : j < n := by simp [EF.lowerTop, hdlen] at hj; omega
    have hgi := EF.lowerTop_getD n w i (by omega)
    have hgi1 := EF.lowerTop_getD n w (i + 1) (by omega)
    have hgj := EF.lowerTop_getD n w j (by omega)
    have hmi := (hmem (w.getD i 0)).mp (EF.g_mem w i (by omega))
    have hmi1 := (hmem (w.getD (i + 1) 0)).mp (EF.g_mem w (i + 1) (by omega))
    have hmj := (hmem (w.getD j 0)).mp (EF.g_mem w j (by omega))
    have hni := hne_n i (by omega)
    have hni1 := hne_n (i + 1) (by omega)
    have hnj := hne_n j (by omega)
    rw [hgi, hgi1, hgj] at hbad
    split_ifs at hbad <;> try omega
    all_goals exact hf i j hij (by omega) (by omega)
  · rintro ⟨a, b, c, hab, hbc, hc, h1, h2⟩
    have hc' : c < n := by simp [EF.lowerTop, hdlen] at hc; omega
    have hga := EF.lowerTop_getD n w a (by omega)
    have hgb := EF.lowerTop_getD n w b (by omega)
    have hgc := EF.lowerTop_getD n w c (by omega)
    have hma := (hmem (w.getD a 0)).mp (EF.g_mem w a (by omega))
    have hmb := (hmem (w.getD b 0)).mp (EF.g_mem w b (by omega))
    have hmc := (hmem (w.getD c 0)).mp (EF.g_mem w c (by omega))
    have hna := hne_n a (by omega); have hnb := hne_n b (by omega); have hnc := hne_n c (by omega)
    rw [hgc, hgb] at h1; rw [hgb, hga] at h2
    apply h321
    refine ⟨a, b, c, hab, hbc, by omega, ?_, ?_⟩
    · split_ifs at h1 <;> omega
    · split_ifs at h2 <;> omega

theorem EF.lowerTop_no14253 (n : ℕ) (w : List ℕ) (hp : w.Perm (List.range' 1 (n + 1)))
    (hlast : w.getD n 0 = n) (hA : ¬ EF.Has14253 w) : ¬ EF.Has14253 (EF.lowerTop n w) := by
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts (n + 1) w hp
  have hdlen : w.dropLast.length = n := by simp [hlen]
  have hne_n : ∀ i < n, w.getD i 0 ≠ n := by
    intro i hi h
    have := EF.g_inj w hnd i n (by omega) (by omega) (h.trans hlast.symm)
    omega
  rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, he, h1, h2, h3, h4⟩
  have he' : e < n := by simp [EF.lowerTop, hdlen] at he; omega
  have hga := EF.lowerTop_getD n w a (by omega)
  have hgb := EF.lowerTop_getD n w b (by omega)
  have hgc := EF.lowerTop_getD n w c (by omega)
  have hgd := EF.lowerTop_getD n w d (by omega)
  have hge := EF.lowerTop_getD n w e (by omega)
  have hma := (hmem (w.getD a 0)).mp (EF.g_mem w a (by omega))
  have hmb := (hmem (w.getD b 0)).mp (EF.g_mem w b (by omega))
  have hmc := (hmem (w.getD c 0)).mp (EF.g_mem w c (by omega))
  have hmd := (hmem (w.getD d 0)).mp (EF.g_mem w d (by omega))
  have hme := (hmem (w.getD e 0)).mp (EF.g_mem w e (by omega))
  have hna := hne_n a (by omega); have hnb := hne_n b (by omega); have hnc := hne_n c (by omega)
  have hnd' := hne_n d (by omega); have hne' := hne_n e (by omega)
  rw [hga, hgc] at h1; rw [hgc, hge] at h2; rw [hge, hgb] at h3; rw [hgb, hgd] at h4
  apply hA
  refine ⟨a, b, c, d, e, hab, hbc, hcd, hde, by omega, ?_, ?_, ?_, ?_⟩
  · split_ifs at h1 <;> omega
  · split_ifs at h2 <;> omega
  · split_ifs at h3 <;> omega
  · split_ifs at h4 <;> omega

theorem EF.AvA_end_pred_ncard (n : ℕ) (hn : 1 ≤ n) :
    {w ∈ EF.AvA (n + 1) | w.getD n 0 = n}.ncard = (EF.AvA n).ncard := by
  symm
  refine EF.ncard_bij (EF.AvA n) {w ∈ EF.AvA (n + 1) | w.getD n 0 = n} (EF.AvA_finite n)
    (EF.raiseTop n) (EF.lowerTop n) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hlen, _, _⟩ := EF.perm_facts n u hu.1.1
    exact ⟨⟨EF.raiseTop_good n hn u hu.1, EF.raiseTop_no14253 n u hu.1.1 hu.2⟩,
      EF.raiseTop_getD_last n u hlen⟩
  · intro w hw
    exact ⟨EF.lowerTop_good n hn w hw.1.1 hw.2,
      EF.lowerTop_no14253 n w hw.1.1.1 hw.2 hw.1.2⟩
  · intro u hu
    obtain ⟨_, _, hmem⟩ := EF.perm_facts n u hu.1.1
    unfold EF.lowerTop EF.raiseTop
    rw [List.dropLast_concat, List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x hx
    have := (hmem x).mp hx
    simp only [Function.comp_apply]
    (try simp only [id_eq]); split_ifs <;> omega
  · intro w hw
    obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts (n + 1) w hw.1.1.1
    have hwne : w ≠ [] := by intro h; subst h; simp at hlen
    have hgl : w.getLast hwne = n := by
      rw [List.getLast_eq_getElem]
      have := EF.g_eq w n (by omega)
      simpa [hlen] using this.symm.trans hw.2
    have heq : w = w.dropLast ++ [n] := by
      rw [← hgl]; exact (List.dropLast_append_getLast hwne).symm
    have hno_n : n ∉ w.dropLast := by
      intro hm
      have hnd' : (w.dropLast ++ [n]).Nodup := heq ▸ hnd
      rw [List.nodup_append] at hnd'
      exact hnd'.2.2 n hm n (by simp) rfl
    unfold EF.raiseTop EF.lowerTop
    rw [List.map_map]
    have hmap : w.dropLast.map ((fun x => if x = n then n + 1 else x) ∘ fun x => if x = n + 1 then n else x) = w.dropLast := by
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro x hx
      have hxn : x ≠ n := fun h => hno_n (h ▸ hx)
      simp only [Function.comp_apply]
      (try simp only [id_eq]); split_ifs <;> omega
    rw [hmap, ← heq]

theorem EF.range'_add (s a b : ℕ) :
    List.range' s a ++ List.range' (s + a) b = List.range' s (a + b) := by
  have h := List.range'_append (s := s) (m := a) (n := b) (step := 1)
  simpa using h.symm

def EF.formA (n k t : ℕ) : List ℕ :=
  [k + 1, 1] ++ List.range' 2 t ++ List.range' (k + 2) (n - k) ++ List.range' (2 + t) (k - 2 - t) ++ [k]

theorem EF.formA_length (n k t : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ n - 1) (ht : t ≤ k - 2) :
    (EF.formA n k t).length = n + 1 := by
  simp only [EF.formA, List.length_append, List.length_cons, List.length_nil, List.length_range']
  omega

theorem EF.formA_getD (n k t i : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ n - 1) (ht : t ≤ k - 2) (hi : i < n + 1) :
    (EF.formA n k t).getD i 0 =
      if i = 0 then k + 1
      else if i = 1 then 1
      else if i < 2 + t then i
      else if i < 2 + t + (n - k) then k + 2 + (i - (2 + t))
      else if i < n then 2 + t + (i - (2 + t + (n - k)))
      else k := by
  unfold EF.formA
  set L1 := [k + 1, 1]
  set L2 := List.range' 2 t
  set L3 := List.range' (k + 2) (n - k)
  set L4 := List.range' (2 + t) (k - 2 - t)
  set L5 := [k]
  have h1 : L1.length = 2 := rfl
  have h2 : L2.length = t := List.length_range'
  have h3 : L3.length = n - k := List.length_range'
  have h4 : L4.length = k - 2 - t := List.length_range'
  have h5 : L5.length = 1 := rfl
  by_cases c0 : i = 0
  · subst c0
    rw [EF.getD_append_left _ _ 0 (by simp [h1, h2, h3, h4])]
    rw [EF.getD_append_left _ _ 0 (by simp [h1, h2, h3])]
    rw [EF.getD_append_left _ _ 0 (by simp [h1, h2])]
    rw [EF.getD_append_left _ _ 0 (by simp [h1])]
    rfl
  · by_cases c1 : i = 1
    · subst c1
      rw [EF.getD_append_left _ _ 1 (by simp [h1, h2, h3, h4]; omega)]
      rw [EF.getD_append_left _ _ 1 (by simp [h1, h2, h3]; omega)]
      rw [EF.getD_append_left _ _ 1 (by simp [h1, h2]; omega)]
      rw [EF.getD_append_left _ _ 1 (by simp [h1])]
      rfl
    · by_cases c2 : i < 2 + t
      · simp only [c0, c1, c2, ↓reduceIte]
        rw [EF.getD_append_left _ _ i (by simp [h1, h2, h3, h4]; omega)]
        rw [EF.getD_append_left _ _ i (by simp [h1, h2, h3]; omega)]
        rw [EF.getD_append_left _ _ i (by simp [h1, h2]; omega)]
        rw [EF.getD_append_right _ _ i (by simp [h1]; omega) (by simp [h1, h2]; omega)]
        simp only [h1]
        rw [EF.g_eq L2 (i - 2) (by omega), EF.range'_get]
        omega
      · by_cases c3 : i < 2 + t + (n - k)
        · simp only [c0, c1, c2, c3, ↓reduceIte]
          rw [EF.getD_append_left _ _ i (by simp [h1, h2, h3, h4]; omega)]
          rw [EF.getD_append_left _ _ i (by simp [h1, h2, h3]; omega)]
          rw [EF.getD_append_right _ _ i (by simp [h1, h2]; omega) (by simp [h1, h2, h3]; omega)]
          simp only [List.length_append, h1, h2]
          rw [EF.g_eq L3 (i - (2 + t)) (by omega), EF.range'_get]
        · by_cases c4 : i < n
          · simp only [c0, c1, c2, c3, c4, ↓reduceIte]
            rw [EF.getD_append_left _ _ i (by simp [h1, h2, h3, h4]; omega)]
            rw [EF.getD_append_right _ _ i (by simp [h1, h2, h3]; omega) (by simp [h1, h2, h3, h4]; omega)]
            simp only [List.length_append, h1, h2, h3]
            rw [EF.g_eq L4 (i - (2 + t + (n - k))) (by omega), EF.range'_get]
          · simp only [c0, c1, c2, c3, c4, ↓reduceIte]
            rw [EF.getD_append_right _ _ i (by simp [h1, h2, h3, h4]; omega) (by simp [h1, h2, h3, h4, h5]; omega)]
            simp only [List.length_append, h1, h2, h3, h4]
            have : i - (2 + t + (n - k) + (k - 2 - t)) = 0 := by omega
            rw [this]; rfl

theorem EF.formA_perm (n k t : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ n - 1) (ht : t ≤ k - 2) :
    (EF.formA n k t).Perm (List.range' 1 (n + 1)) := by
  unfold EF.formA
  have h1 : List.range' 2 t ++ List.range' (2 + t) (k - 2 - t) = List.range' 2 (k - 2) := by
    rw [EF.range'_add]; congr 1; omega
  have h2 : List.range' 1 (n + 1) = [1] ++ List.range' 2 (k - 2) ++ [k] ++ [k + 1] ++ List.range' (k + 2) (n - k) := by
    have a1 : [1] ++ List.range' 2 (k - 2) = List.range' 1 (k - 1) := by
      have : ([1] : List ℕ) = List.range' 1 1 := rfl
      rw [this, EF.range'_add]; congr 1; omega
    have a2 : List.range' 1 (k - 1) ++ [k] = List.range' 1 k := by
      have : ([k] : List ℕ) = List.range' (1 + (k - 1)) 1 := by simp; omega
      rw [this, EF.range'_add]; congr 1; omega
    have a3 : List.range' 1 k ++ [k + 1] = List.range' 1 (k + 1) := by
      have : ([k + 1] : List ℕ) = List.range' (1 + k) 1 := by simp; omega
      rw [this, EF.range'_add]
    have a4 : List.range' 1 (k + 1) ++ List.range' (k + 2) (n - k) = List.range' 1 (n + 1) := by
      have : k + 2 = 1 + (k + 1) := by omega
      rw [this, EF.range'_add]; congr 1; omega
    rw [a1, a2, a3, a4]
  rw [h2]
  have hp1 : ([k + 1, 1] ++ List.range' 2 t ++ List.range' (k + 2) (n - k) ++ List.range' (2 + t) (k - 2 - t) ++ [k]).Perm
      ([1] ++ (List.range' 2 t ++ List.range' (2 + t) (k - 2 - t)) ++ [k] ++ [k + 1] ++ List.range' (k + 2) (n - k)) := by
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  rw [h1] at hp1
  exact hp1

theorem EF.formA_mem_AvA (n k t : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ n - 1) (ht : t ≤ k - 2) :
    EF.formA n k t ∈ EF.AvA (n + 1) := by
  set w := EF.formA n k t
  have hlen : w.length = n + 1 := EF.formA_length n k t hk1 hk2 ht
  have hget : ∀ i < n + 1, w.getD i 0 =
      if i = 0 then k + 1
      else if i = 1 then 1
      else if i < 2 + t then i
      else if i < 2 + t + (n - k) then k + 2 + (i - (2 + t))
      else if i < n then 2 + t + (i - (2 + t + (n - k)))
      else k := fun i hi => EF.formA_getD n k t i hk1 hk2 ht hi

  let S1 : ℕ → Prop := fun i => i = 0 ∨ (2 + t ≤ i ∧ i < 2 + t + (n - k))
  have hS1_val : ∀ i < n + 1, S1 i → k + 1 ≤ w.getD i 0 := by
    intro i hi hS
    rw [hget i hi]
    rcases hS with rfl | ⟨h1, h2⟩
    · simp
    · simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show ¬(i < 2 + t) by omega, h2, ↓reduceIte]; omega
  have hS2_val : ∀ i < n + 1, ¬ S1 i → w.getD i 0 ≤ k := by
    intro i hi hS
    rw [hget i hi]
    have h0 : i ≠ 0 := fun h => hS (Or.inl h)
    simp only [h0, ↓reduceIte]
    split_ifs <;> omega
  have hS1_inc : ∀ i j, i < j → j < n + 1 → S1 i → S1 j → w.getD i 0 < w.getD j 0 := by
    intro i j hij hj hiS hjS
    rw [hget i (by omega), hget j hj]
    rcases hiS with rfl | ⟨hi1, hi2⟩ <;> rcases hjS with rfl | ⟨hj1, hj2⟩
    · omega
    · simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, show ¬(j < 2 + t) by omega, hj2, ↓reduceIte]; omega
    · omega
    · simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show ¬(i < 2 + t) by omega, hi2,
        show j ≠ 0 by omega, show j ≠ 1 by omega, show ¬(j < 2 + t) by omega, hj2, ↓reduceIte]; omega
  have hS2_inc : ∀ i j, i < j → j < n + 1 → ¬ S1 i → ¬ S1 j → w.getD i 0 < w.getD j 0 := by
    intro i j hij hj hiS hjS
    rw [hget i (by omega), hget j hj]
    have hi0 : i ≠ 0 := fun h => hiS (Or.inl h)
    have hj0 : j ≠ 0 := fun h => hjS (Or.inl h)
    have hni : ¬(2 + t ≤ i ∧ i < 2 + t + (n - k)) := fun h => hiS (Or.inr h)
    have hnj : ¬(2 + t ≤ j ∧ j < 2 + t + (n - k)) := fun h => hjS (Or.inr h)
    simp only [hi0, hj0, ↓reduceIte]
    by_cases ci1 : i = 1
    · subst ci1
      simp only [↓reduceIte, show j ≠ 1 by omega]
      split_ifs <;> omega
    · by_cases ci2 : i < 2 + t
      · simp only [ci1, ci2, ↓reduceIte, show j ≠ 1 by omega]
        split_ifs <;> omega
      · have hi_ge : 2 + t + (n - k) ≤ i := by omega
        simp only [ci1, ci2, show ¬(i < 2 + t + (n - k)) by omega, show i < n by omega,
          show j ≠ 1 by omega, show ¬(j < 2 + t) by omega, show ¬(j < 2 + t + (n - k)) by omega, ↓reduceIte]
        split_ifs <;> omega
  refine ⟨⟨EF.formA_perm n k t hk1 hk2 ht, ?_, ?_⟩, ?_⟩
  ·
    intro i j hij hj ⟨heq, hlt⟩
    rw [hlen] at hj
    have hgi := hget i (by omega)
    have hgi1 := hget (i + 1) (by omega)
    have hgj := hget j hj

    by_cases c0 : i = 0
    · subst c0; rw [hgi] at heq; rw [hgi1] at hlt; simp at heq hlt
    · by_cases c1 : i = 1
      · subst c1; rw [hgi] at heq; simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at heq; rw [hgj] at heq; split_ifs at heq <;> omega
      · by_cases c2 : i < 2 + t
        · rw [hgi] at heq; simp only [c0, c1, c2, ↓reduceIte] at heq
          rw [hgj] at heq; split_ifs at heq <;> omega
        · by_cases c3 : i < 2 + t + (n - k)
          · rw [hgi] at heq; simp only [c0, c1, c2, c3, ↓reduceIte] at heq
            rw [hgj] at heq; split_ifs at heq <;> omega
          · rw [hgi] at heq; simp only [c0, c1, c2, c3, show i < n by omega, ↓reduceIte] at heq
            rw [hgj] at heq; split_ifs at heq <;> omega
  ·
    rintro ⟨a, b, c, hab, hbc, hc, h1, h2⟩
    rw [hlen] at hc
    by_cases ha : S1 a <;> by_cases hb : S1 b <;> by_cases hc' : S1 c
    · have := hS1_inc a b hab (by omega) ha hb; omega
    · have := hS1_inc a b hab (by omega) ha hb; omega
    · have := hS1_inc a c (by omega) hc ha hc'; omega
    · have := hS2_inc b c hbc hc hb hc'; omega
    · have := hS2_val a (by omega) ha; have := hS1_val b (by omega) hb; omega
    · have := hS2_val a (by omega) ha; have := hS1_val b (by omega) hb; omega
    · have := hS2_inc a b hab (by omega) ha hb; omega
    · have := hS2_inc a b hab (by omega) ha hb; omega
  ·
    rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, he, h1, h2, h3, h4⟩
    rw [hlen] at he
    have hbS : S1 b := by
      by_contra hbn
      by_cases hcS : S1 c
      · have := hS2_val b (by omega) hbn; have := hS1_val c (by omega) hcS; omega
      · have := hS2_inc b c hbc (by omega) hbn hcS; omega
    have hcN : ¬ S1 c := by
      intro hcS
      have := hS1_inc b c hbc (by omega) hbS hcS; omega
    have hdS : S1 d := by
      by_contra hdn
      by_cases heS : S1 e
      · have := hS2_val d (by omega) hdn; have := hS1_val e he heS; omega
      · have := hS2_inc d e hde he hdn heS; omega
    rcases hbS with hb0 | ⟨hb1, hb2⟩
    · omega
    · rcases hdS with hd0 | ⟨hd1, hd2⟩
      · omega
      · exact hcN (Or.inr ⟨by omega, by omega⟩)

theorem EF.AvA_mid_eq_formA (n : ℕ) (w : List ℕ) (hw : w ∈ EF.AvA (n + 1))
    (hk1 : 2 ≤ w.getD n 0) (hk2 : w.getD n 0 ≤ n - 1) :
    ∃ t ≤ w.getD n 0 - 2, w = EF.formA n (w.getD n 0) t := by
  set k := w.getD n 0
  obtain ⟨⟨hp, hf, h321⟩, hA⟩ := hw
  obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts (n + 1) w hp
  have hposk : EF.Pos w k = n := EF.idx_unique w hnd k n (by omega) rfl
  have hkw : k ∈ w := (hmem k).mpr (by omega)
  have hbig_lrm : ∀ x, k + 1 ≤ x → x ≤ n + 1 → EF.IsL w x := by
    intro x hx1 hx2 y hy hlt
    by_contra hcon
    push Not at hcon
    have hne : y ≠ x := fun h => by subst h; omega
    have hxw : x ∈ w := (hmem x).mpr (by omega)
    have hpx : EF.Pos w x < n := by
      have h1 := EF.pos_lt w x hxw
      have h2 : EF.Pos w x ≠ n := fun h => by
        have := EF.pos_get w x hxw; rw [h] at this; omega
      omega
    apply h321
    refine ⟨EF.Pos w y, EF.Pos w x, n, hlt, hpx, by omega, ?_, ?_⟩
    · rw [EF.pos_get w x hxw]; omega
    · rw [EF.pos_get w x hxw, EF.pos_get w y hy]; omega
  have hk1w : k + 1 ∈ w := (hmem (k + 1)).mpr (by omega)
  have htopw : n + 1 ∈ w := (hmem (n + 1)).mpr (by omega)
  have h1w : 1 ∈ w := (hmem 1).mpr (by omega)
  have hpos_k1_zero : EF.Pos w (k + 1) = 0 := by
    by_contra hne0
    set q := EF.Pos w (k + 1)
    have hqpos : 0 < q := by omega
    have hqget : w.getD q 0 = k + 1 := EF.pos_get w (k + 1) hk1w
    have hq_lt_top : q < EF.Pos w (n + 1) := by
      by_contra hcon
      push Not at hcon
      have hne : EF.Pos w (n + 1) ≠ q := fun h => by
        have := EF.pos_get w (n + 1) htopw; rw [h, hqget] at this; omega
      have := hbig_lrm (k + 1) (by omega) (by omega) (n + 1) htopw (by omega)
      omega
    have htop_lt_n : EF.Pos w (n + 1) < n := by
      have h1 := EF.pos_lt w (n + 1) htopw
      have h2 : EF.Pos w (n + 1) ≠ n := fun h => by
        have := EF.pos_get w (n + 1) htopw; rw [h] at this; omega
      omega
    have hq1_lt_n : q + 1 < n := by omega
    have hq1_lt : w.getD (q + 1) 0 < k + 1 := by
      by_contra hcon
      push Not at hcon
      have hne : w.getD (q + 1) 0 ≠ k + 1 := fun h => by
        have := EF.g_inj w hnd (q + 1) q (by omega) (by omega) (h.trans hqget.symm)
        omega
      have hlt : w.getD q 0 < w.getD (q + 1) 0 := by rw [hqget]; omega
      have := EF.fish_pred w hf hnd q (by omega) hlt n (by omega) (by rw [hqget])
      omega
    have hq1_ne_k : w.getD (q + 1) 0 ≠ k := fun h => by
      have := EF.g_inj w hnd (q + 1) n (by omega) (by omega) h
      omega
    have hq1_lt_top : q + 1 < EF.Pos w (n + 1) := by
      have hne : q + 1 ≠ EF.Pos w (n + 1) := fun h => by
        have := EF.pos_get w (n + 1) htopw; rw [← h] at this; omega
      omega
    have hone : w.getD 0 0 = 1 ∨ w.getD 1 0 = 1 := EF.one_pos (n + 1) w (by omega) hp hf h321
    have hp1_lt_q : EF.Pos w 1 < q := by
      rcases hone with h0 | h1
      · have : EF.Pos w 1 = 0 := EF.idx_unique w hnd 1 0 (by omega) h0
        omega
      · have hp1 : EF.Pos w 1 = 1 := EF.idx_unique w hnd 1 1 (by omega) h1
        have hqne1 : q ≠ 1 := fun h => by rw [h, h1] at hqget; omega
        omega
    have hq1_gt_1 : 1 < w.getD (q + 1) 0 := by
      have hmemq1 := (hmem (w.getD (q + 1) 0)).mp (EF.g_mem w (q + 1) (by omega))
      have hne1 : w.getD (q + 1) 0 ≠ 1 := fun h => by
        have : EF.Pos w 1 = q + 1 := EF.idx_unique w hnd 1 (q + 1) (by omega) h
        omega
      omega
    apply hA
    refine ⟨EF.Pos w 1, q, q + 1, EF.Pos w (n + 1), n, hp1_lt_q, by omega, hq1_lt_top, htop_lt_n, by omega, ?_, ?_, ?_, ?_⟩
    · rw [EF.pos_get w 1 h1w]; omega
    · omega
    · rw [hqget]; omega
    · rw [hqget, EF.pos_get w (n + 1) htopw]; omega
  have hw0 : w.getD 0 0 = k + 1 := by
    have := EF.pos_get w (k + 1) hk1w
    rwa [hpos_k1_zero] at this
  have hw1 : w.getD 1 0 = 1 := by
    rcases EF.one_pos (n + 1) w (by omega) hp hf h321 with h0 | h1
    · omega
    · exact h1
  have hpos1 : EF.Pos w 1 = 1 := EF.idx_unique w hnd 1 1 (by omega) hw1
  have hbig_inc : ∀ x y, k + 2 ≤ x → x < y → y ≤ n + 1 → EF.Pos w x < EF.Pos w y := by
    intro x y hx1 hxy hy2
    by_contra hcon
    push Not at hcon
    have hxw : x ∈ w := (hmem x).mpr (by omega)
    have hyw : y ∈ w := (hmem y).mpr (by omega)
    have hne : EF.Pos w y ≠ EF.Pos w x := fun h => by
      have := EF.pos_inj w y x hyw hxw h; omega
    have := hbig_lrm x (by omega) (by omega) y hyw (by omega)
    omega
  have hsmall_nl : ∀ x, 2 ≤ x → x ≤ k - 1 → ¬ EF.IsL w x := by
    intro x hx1 hx2 h
    have hxw : x ∈ w := (hmem x).mpr (by omega)
    have hpx : 0 < EF.Pos w x := by
      by_contra h0
      have h0' : EF.Pos w x = 0 := by omega
      have := EF.pos_get w x hxw
      rw [h0', hw0] at this; omega
    have := h (k + 1) hk1w (by omega)
    omega
  have hsmall_inc : ∀ x y, 2 ≤ x → x < y → y ≤ k - 1 → EF.Pos w x < EF.Pos w y := by
    intro x y hx1 hxy hy2
    by_contra hcon
    push Not at hcon
    have hxw : x ∈ w := (hmem x).mpr (by omega)
    have hyw : y ∈ w := (hmem y).mpr (by omega)
    have hne : EF.Pos w y ≠ EF.Pos w x := fun h => by
      have := EF.pos_inj w y x hyw hxw h; omega
    have := EF.nonlrm_increasing w hnd h321 y x hyw hxw (hsmall_nl y (by omega) hy2) (by omega)
    omega
  have hk2w : k + 2 ∈ w := (hmem (k + 2)).mpr (by omega)
  have hno_between : ∀ x, 2 ≤ x → x ≤ k - 1 → ¬ (EF.Pos w (k + 2) < EF.Pos w x ∧ EF.Pos w x < EF.Pos w (n + 1)) := by
    intro x hx1 hx2 ⟨h1, h2⟩
    have hxw : x ∈ w := (hmem x).mpr (by omega)
    have hk2_lt_top : k + 2 < n + 1 := by
      by_contra hcon
      have : k + 2 = n + 1 := by omega
      rw [this] at h1; omega
    have h1_lt_k2 : 1 < EF.Pos w (k + 2) := by
      have hne0 : EF.Pos w (k + 2) ≠ 0 := fun h => by
        have := EF.pos_get w (k + 2) hk2w; rw [h, hw0] at this; omega
      have hne1 : EF.Pos w (k + 2) ≠ 1 := fun h => by
        have := EF.pos_get w (k + 2) hk2w; rw [h, hw1] at this; omega
      omega
    have htop_lt_n : EF.Pos w (n + 1) < n := by
      have hlt := EF.pos_lt w (n + 1) htopw
      have hne : EF.Pos w (n + 1) ≠ n := fun h => by
        have := EF.pos_get w (n + 1) htopw; rw [h] at this; omega
      omega
    apply hA
    refine ⟨1, EF.Pos w (k + 2), EF.Pos w x, EF.Pos w (n + 1), n, h1_lt_k2, h1, h2, htop_lt_n, by omega, ?_, ?_, ?_, ?_⟩
    · rw [hw1, EF.pos_get w x hxw]; omega
    · rw [EF.pos_get w x hxw]; omega
    · rw [EF.pos_get w (k + 2) hk2w]; omega
    · rw [EF.pos_get w (k + 2) hk2w, EF.pos_get w (n + 1) htopw]; omega
  have hpk2_ge2 : 2 ≤ EF.Pos w (k + 2) := by
    have hne0 : EF.Pos w (k + 2) ≠ 0 := fun h => by
      have := EF.pos_get w (k + 2) hk2w; rw [h, hw0] at this; omega
    have hne1 : EF.Pos w (k + 2) ≠ 1 := fun h => by
      have := EF.pos_get w (k + 2) hk2w; rw [h, hw1] at this; omega
    omega
  set t := EF.Pos w (k + 2) - 2
  have hpk2_lt : EF.Pos w (k + 2) < n + 1 := by
    have := EF.pos_lt w (k + 2) hk2w; omega
  have ht_le : t ≤ k - 2 := by
    have hsub : (Finset.Ico 2 (EF.Pos w (k + 2))).image (fun i => w.getD i 0) ⊆ Finset.Ico 2 k := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      simp only [Finset.mem_Ico] at hi ⊢
      have hmi := (hmem (w.getD i 0)).mp (EF.g_mem w i (by omega))
      have hne1 : w.getD i 0 ≠ 1 := fun h => by
        have := EF.g_inj w hnd i 1 (by omega) (by omega) (h.trans hw1.symm); omega
      have hnek : w.getD i 0 ≠ k := fun h => by
        have := EF.g_inj w hnd i n (by omega) (by omega) h; omega
      have hnek1 : w.getD i 0 ≠ k + 1 := fun h => by
        have := EF.g_inj w hnd i 0 (by omega) (by omega) (h.trans hw0.symm); omega
      have hlt_k2 : w.getD i 0 < k + 2 := by
        by_contra hcon
        push Not at hcon
        have hv_pos : EF.Pos w (w.getD i 0) = i := EF.pos_of_get w hnd i (by omega)
        by_cases heq : w.getD i 0 = k + 2
        · rw [heq] at hv_pos; omega
        · have := hbig_inc (k + 2) (w.getD i 0) (by omega) (by omega) hmi.2
          omega
      omega
    have hcard := Finset.card_le_card hsub
    have hinj : Set.InjOn (fun i => w.getD i 0) ↑(Finset.Ico 2 (EF.Pos w (k + 2))) := by
      intro i hi j hj hij
      simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
      exact EF.g_inj w hnd i j (by omega) (by omega) hij
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico, Nat.card_Ico] at hcard
    omega
  refine ⟨t, ht_le, ?_⟩
  have hcard_pos : ∀ x, x ∈ w → EF.Pos w x = (w.toFinset.filter (fun y => EF.Pos w y < EF.Pos w x)).card :=
    fun x hx => EF.idx_eq_card w hnd x hx
  have hpos_big : ∀ x, k + 2 ≤ x → x ≤ n + 1 → EF.Pos w x = 2 + t + (x - (k + 2)) := by
    intro x hx1 hx2
    have hxw : x ∈ w := (hmem x).mpr (by omega)
    have hfilt : w.toFinset.filter (fun y => EF.Pos w y < EF.Pos w x) =
        w.toFinset.filter (fun y => EF.Pos w y < EF.Pos w (k + 2)) ∪ Finset.Ico (k + 2) x := by
      ext y
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_union, Finset.mem_Ico]
      constructor
      · rintro ⟨hy, hylt⟩
        by_cases h1 : EF.Pos w y < EF.Pos w (k + 2)
        · left; exact ⟨hy, h1⟩
        · right
          have hmy := (hmem y).mp hy
          have hne1 : y ≠ 1 := fun h => by subst h; omega
          have hnek1 : y ≠ k + 1 := fun h => by subst h; omega
          have hnek : y ≠ k := fun h => by subst h; have := EF.pos_lt w x hxw; omega
          have hge : k + 2 ≤ y := by
            by_contra hcon
            push Not at hcon
            have hnb := hno_between y (by omega) (by omega)
            have hlt_top : EF.Pos w y < EF.Pos w (n + 1) := by
              by_cases hxtop : x = n + 1
              · rw [hxtop] at hylt; exact hylt
              · exact lt_trans hylt (hbig_inc x (n + 1) hx1 (by omega) (by omega))
            have hne_k2 : EF.Pos w y ≠ EF.Pos w (k + 2) := fun h => by
              have := EF.pos_inj w y (k + 2) hy hk2w h; omega
            exact hnb ⟨by omega, hlt_top⟩
          have hlt : y < x := by
            by_contra hcon
            push Not at hcon
            by_cases heq : y = x
            · subst heq; omega
            · have := hbig_inc x y hx1 (by omega) hmy.2; omega
          exact ⟨hge, hlt⟩
      · rintro (⟨hy, h1⟩ | ⟨hge, hlt⟩)
        · refine ⟨hy, ?_⟩
          by_cases heq : x = k + 2
          · rw [heq]; exact h1
          · exact lt_trans h1 (hbig_inc (k + 2) x (by omega) (by omega) hx2)
        · exact ⟨(hmem y).mpr (by omega), hbig_inc y x hge hlt hx2⟩
    have hdisj : Disjoint (w.toFinset.filter (fun y => EF.Pos w y < EF.Pos w (k + 2))) (Finset.Ico (k + 2) x) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_filter, List.mem_toFinset] at hy1
      simp only [Finset.mem_Ico] at hy2
      by_cases heq : y = k + 2
      · rw [heq] at hy1; omega
      · have := hbig_inc (k + 2) y (by omega) (by omega) (by omega); omega
    rw [hcard_pos x hxw, hfilt, Finset.card_union_of_disjoint hdisj, ← hcard_pos (k + 2) hk2w, Nat.card_Ico]
    omega
  have hsmall_before : w.toFinset.filter (fun y => EF.Pos w y < EF.Pos w (k + 2)) =
      insert 1 (insert (k + 1) (Finset.Ico 2 (2 + t))) := by
    set A := w.toFinset.filter (fun y => EF.Pos w y < EF.Pos w (k + 2) ∧ 2 ≤ y ∧ y ≤ k - 1)
    have hsplit : w.toFinset.filter (fun y => EF.Pos w y < EF.Pos w (k + 2)) =
        insert 1 (insert (k + 1) A) := by
      ext y
      simp only [A, Finset.mem_filter, List.mem_toFinset, Finset.mem_insert]
      constructor
      · rintro ⟨hy, hlt⟩
        have hmy := (hmem y).mp hy
        by_cases h1 : y = 1
        · left; exact h1
        · by_cases hk1' : y = k + 1
          · right; left; exact hk1'
          · right; right
            have hnek : y ≠ k := fun h => by subst h; omega
            have hlt_k2 : y < k + 2 := by
              by_contra hcon
              push Not at hcon
              by_cases heq : y = k + 2
              · subst heq; omega
              · have := hbig_inc (k + 2) y (by omega) (by omega) hmy.2; omega
            exact ⟨hy, hlt, by omega, by omega⟩
      · rintro (rfl | rfl | ⟨hy, hlt, _, _⟩)
        · exact ⟨h1w, by omega⟩
        · exact ⟨hk1w, by omega⟩
        · exact ⟨hy, hlt⟩
    have hA_card : A.card = t := by
      have h1not : (1 : ℕ) ∉ insert (k + 1) A := by simp [A]; omega
      have hk1not : k + 1 ∉ A := by simp [A]
      have hc := hcard_pos (k + 2) hk2w
      rw [hsplit, Finset.card_insert_of_notMem h1not, Finset.card_insert_of_notMem hk1not] at hc
      omega
    have hA_eq : A = Finset.Ico 2 (2 + t) := by
      have hsub : Finset.Ico 2 (2 + t) ⊆ A := by
        intro x hx
        simp only [Finset.mem_Ico] at hx
        by_contra hxA
        have hlt_x : A ⊆ Finset.Ico 2 x := by
          intro y hy0
          have hy := hy0
          simp only [A, Finset.mem_filter, List.mem_toFinset] at hy
          simp only [Finset.mem_Ico]
          refine ⟨hy.2.2.1, ?_⟩
          by_contra hcon
          push Not at hcon
          have hxy : x ≠ y := fun h => hxA (h ▸ hy0)
          have hpxy := hsmall_inc x y hx.1 (by omega) hy.2.2.2
          exact hxA (by simp only [A, Finset.mem_filter, List.mem_toFinset]; exact ⟨(hmem x).mpr (by omega), lt_trans hpxy hy.2.1, hx.1, by omega⟩)
        have := Finset.card_le_card hlt_x
        rw [hA_card, Nat.card_Ico] at this
        omega
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hA_card, Nat.card_Ico]; omega)).symm
    rw [hsplit, hA_eq]
  apply List.ext_getElem
  · rw [hlen, EF.formA_length n k t hk1 hk2 ht_le]
  · intro i hi1 hi2
    rw [← EF.g_eq w i hi1, ← EF.g_eq (EF.formA n k t) i hi2]
    rw [EF.formA_getD n k t i hk1 hk2 ht_le (by omega)]
    by_cases c0 : i = 0
    · subst c0; simpa using hw0
    · by_cases c1 : i = 1
      · subst c1; simpa using hw1
      · by_cases c2 : i < 2 + t
        · simp only [c0, c1, c2, ↓reduceIte]
          have hiw : i ∈ w := (hmem i).mpr (by omega)
          have hi_ge2 : 2 ≤ EF.Pos w i := by
            have hne0 : EF.Pos w i ≠ 0 := fun h => by
              have := EF.pos_get w i hiw; rw [h, hw0] at this; omega
            have hne1 : EF.Pos w i ≠ 1 := fun h => by
              have := EF.pos_get w i hiw; rw [h, hw1] at this; omega
            omega
          have hfilt : w.toFinset.filter (fun y => EF.Pos w y < EF.Pos w i) =
              insert 1 (insert (k + 1) (Finset.Ico 2 i)) := by
            have hi_lt_k2 : EF.Pos w i < EF.Pos w (k + 2) := by
              have : i ∈ insert 1 (insert (k + 1) (Finset.Ico 2 (2 + t))) := by
                simp only [Finset.mem_insert, Finset.mem_Ico]; right; right; omega
              rw [← hsmall_before, Finset.mem_filter, List.mem_toFinset] at this
              exact this.2
            ext y
            simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_Ico]
            constructor
            · rintro ⟨hy, hylt⟩
              have hy_bef : y ∈ insert 1 (insert (k + 1) (Finset.Ico 2 (2 + t))) := by
                rw [← hsmall_before, Finset.mem_filter, List.mem_toFinset]
                exact ⟨hy, lt_trans hylt hi_lt_k2⟩
              simp only [Finset.mem_insert, Finset.mem_Ico] at hy_bef
              rcases hy_bef with rfl | rfl | ⟨hy2, hyt⟩
              · left; rfl
              · right; left; rfl
              · right; right
                refine ⟨hy2, ?_⟩
                by_contra hcon
                push Not at hcon
                by_cases heq : y = i
                · subst heq; omega
                · have := hsmall_inc i y (by omega) (by omega) (by omega); omega
            · rintro (rfl | rfl | ⟨hy2, hyi⟩)
              · exact ⟨h1w, by omega⟩
              · exact ⟨hk1w, by omega⟩
              · exact ⟨(hmem y).mpr (by omega), hsmall_inc y i hy2 hyi (by omega)⟩
          have hpi : EF.Pos w i = i := by
            rw [hcard_pos i hiw, hfilt]
            rw [Finset.card_insert_of_notMem (by simp; omega),
                Finset.card_insert_of_notMem (by simp; omega), Nat.card_Ico]
            omega
          have := EF.pos_get w i hiw
          rwa [hpi] at this
        · by_cases c3 : i < 2 + t + (n - k)
          · simp only [c0, c1, c2, c3, ↓reduceIte]
            set x := k + 2 + (i - (2 + t))
            have hxw : x ∈ w := (hmem x).mpr (by omega)
            have hpx : EF.Pos w x = i := by
              rw [hpos_big x (by omega) (by omega)]; omega
            have := EF.pos_get w x hxw
            rwa [hpx] at this
          · by_cases c4 : i < n
            · simp only [c0, c1, c2, c3, c4, ↓reduceIte]
              set x := 2 + t + (i - (2 + t + (n - k)))
              have hxw : x ∈ w := (hmem x).mpr (by omega)
              have hpx_gt : EF.Pos w (n + 1) < EF.Pos w x := by
                have hx_not_bef : ¬ (EF.Pos w x < EF.Pos w (k + 2)) := by
                  intro hlt
                  have : x ∈ insert 1 (insert (k + 1) (Finset.Ico 2 (2 + t))) := by
                    rw [← hsmall_before, Finset.mem_filter, List.mem_toFinset]; exact ⟨hxw, hlt⟩
                  simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
                have hne_k2 : EF.Pos w x ≠ EF.Pos w (k + 2) := fun h => by
                  have := EF.pos_inj w x (k + 2) hxw hk2w h; omega
                have hne_top : EF.Pos w x ≠ EF.Pos w (n + 1) := fun h => by
                  have := EF.pos_inj w x (n + 1) hxw htopw h; omega
                have hnb := hno_between x (by omega) (by omega)
                omega
              have hfilt : w.toFinset.filter (fun y => EF.Pos w y < EF.Pos w x) =
                  insert 1 (insert (k + 1) (Finset.Ico 2 x ∪ Finset.Ico (k + 2) (n + 2))) := by
                ext y
                simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
                constructor
                · rintro ⟨hy, hylt⟩
                  have hmy := (hmem y).mp hy
                  by_cases h1 : y = 1
                  · left; exact h1
                  · by_cases hk1' : y = k + 1
                    · right; left; exact hk1'
                    · right; right
                      have hnek : y ≠ k := fun h => by subst h; have := EF.pos_lt w x hxw; omega
                      by_cases hyb : k + 2 ≤ y
                      · right; omega
                      · left
                        refine ⟨by omega, ?_⟩
                        by_contra hcon
                        push Not at hcon
                        by_cases heq : y = x
                        · subst heq; omega
                        · have := hsmall_inc x y (by omega) (by omega) (by omega); omega
                · rintro (rfl | rfl | ⟨hy2, hyx⟩ | ⟨hyk2, hyn⟩)
                  · exact ⟨h1w, by have := hpos_big (n + 1) (by omega) (by omega); omega⟩
                  · exact ⟨hk1w, by have := hpos_big (n + 1) (by omega) (by omega); omega⟩
                  · exact ⟨(hmem y).mpr (by omega), hsmall_inc y x hy2 hyx (by omega)⟩
                  · refine ⟨(hmem y).mpr (by omega), ?_⟩
                    by_cases heq : y = n + 1
                    · rw [heq]; exact hpx_gt
                    · exact lt_trans (hbig_inc y (n + 1) hyk2 (by omega) (by omega)) hpx_gt
              have hpx : EF.Pos w x = i := by
                rw [hcard_pos x hxw, hfilt]
                rw [Finset.card_insert_of_notMem (by simp; omega),
                    Finset.card_insert_of_notMem (by simp; omega),
                    Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; intro z hz1 hz2; simp at hz1 hz2; omega),
                    Nat.card_Ico, Nat.card_Ico]
                omega
              have := EF.pos_get w x hxw
              rwa [hpx] at this
            · simp only [c0, c1, c2, c3, c4, ↓reduceIte]
              have hin : i = n := by omega
              subst hin; rfl

theorem EF.AvA_mid_ncard (n : ℕ) :
    {w ∈ EF.AvA (n + 1) | 2 ≤ w.getD n 0 ∧ w.getD n 0 ≤ n - 1}.ncard = Nat.choose (n - 1) 2 := by
  let P : Finset (ℕ × ℕ) := (Finset.Icc 2 (n - 1)).sigma (fun k => Finset.range (k - 1)) |>.map
    ⟨fun p => (p.1, p.2), fun a b h => by cases a; cases b; simp at h; obtain ⟨rfl, rfl⟩ := h; rfl⟩
  have hP_card : P.card = Nat.choose (n - 1) 2 := by
    simp only [P, Finset.card_map, Finset.card_sigma, Finset.card_range]
    clear P
    induction n with
    | zero => simp
    | succ m ih =>
      rcases m with _ | m
      · simp
      · rcases m with _ | m
        · simp
        · have h1 : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : m + 2 ∉ Finset.Icc 2 (m + 1) := by simp
          change (∑ x ∈ Finset.Icc 2 (m + 2), (x - 1)) = Nat.choose (m + 2) 2
          rw [h1, Finset.sum_insert hnot]
          have ih' : (∑ x ∈ Finset.Icc 2 (m + 1), (x - 1)) = Nat.choose (m + 1) 2 := ih
          rw [ih', Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]
          change m + 2 - 1 + (m + 1).choose 2 = m + 1 + (m + 1).choose 2
          omega
  rw [← hP_card, ← Set.ncard_coe_finset P]
  symm
  refine EF.ncard_bij (↑P : Set (ℕ × ℕ)) {w ∈ EF.AvA (n + 1) | 2 ≤ w.getD n 0 ∧ w.getD n 0 ≤ n - 1}
    P.finite_toSet
    (fun p => EF.formA n p.1 p.2)
    (fun w => (w.getD n 0, w.idxOf (w.getD n 0 + 2) - 2)) ?_ ?_ ?_ ?_
  · rintro ⟨k, t⟩ hp
    simp only [P, Finset.mem_coe, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
    obtain ⟨⟨k', t'⟩, ⟨⟨hk1, hk2⟩, ht⟩, heq⟩ := hp
    obtain ⟨hk_eq, ht_eq⟩ := Prod.mk.inj heq
    change k' = k at hk_eq; change t' = t at ht_eq; subst k' t'; dsimp only at hk1 hk2 ht
    refine ⟨EF.formA_mem_AvA n k t hk1 hk2 (by omega), ?_⟩
    have hlast := EF.formA_getD n k t n hk1 hk2 (by omega) (by omega)
    simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, show ¬(n < 2 + t) by omega,
      show ¬(n < 2 + t + (n - k)) by omega, lt_irrefl, ↓reduceIte] at hlast
    rw [hlast]; omega
  · intro w hw
    obtain ⟨t, ht, hweq⟩ := EF.AvA_mid_eq_formA n w hw.1 hw.2.1 hw.2.2
    set k := w.getD n 0
    have hk1 : 2 ≤ k := hw.2.1
    have hk2 : k ≤ n - 1 := hw.2.2
    have hidx : w.idxOf (k + 2) = 2 + t := by
      have hnd := (EF.perm_facts (n + 1) w hw.1.1.1).2.1
      have hlen := (EF.perm_facts (n + 1) w hw.1.1.1).1
      apply EF.idx_unique w hnd (k + 2) (2 + t) (by omega)
      rw [hweq, EF.formA_getD n k t (2 + t) hk1 hk2 ht (by omega)]
      simp only [show 2 + t ≠ 0 by omega, show 2 + t ≠ 1 by omega, lt_irrefl,
        show 2 + t < 2 + t + (n - k) by omega, ↓reduceIte]
      omega
    simp only [P, Finset.mem_coe, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
    refine ⟨⟨k, t⟩, ⟨⟨hk1, hk2⟩, ?_⟩, ?_⟩
    · dsimp only; omega
    · simp only [hidx]; change (k, t) = (k, 2 + t - 2); congr 1; omega
  · rintro ⟨k, t⟩ hp
    simp only [P, Finset.mem_coe, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
    obtain ⟨⟨k', t'⟩, ⟨⟨hk1, hk2⟩, ht⟩, heq⟩ := hp
    obtain ⟨hk_eq, ht_eq⟩ := Prod.mk.inj heq
    change k' = k at hk_eq; change t' = t at ht_eq; subst k' t'; dsimp only at hk1 hk2 ht
    have hlast : (EF.formA n k t).getD n 0 = k := by
      rw [EF.formA_getD n k t n hk1 hk2 (by omega) (by omega)]
      simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, show ¬(n < 2 + t) by omega,
        show ¬(n < 2 + t + (n - k)) by omega, lt_irrefl, ↓reduceIte]
    have hnd := (EF.perm_facts (n + 1) (EF.formA n k t) (EF.formA_perm n k t hk1 hk2 (by omega))).2.1
    have hlen := EF.formA_length n k t hk1 hk2 (by omega)
    have hidx : (EF.formA n k t).idxOf (k + 2) = 2 + t := by
      apply EF.idx_unique _ hnd (k + 2) (2 + t) (by omega)
      rw [EF.formA_getD n k t (2 + t) hk1 hk2 (by omega) (by omega)]
      simp only [show 2 + t ≠ 0 by omega, show 2 + t ≠ 1 by omega, lt_irrefl,
        show 2 + t < 2 + t + (n - k) by omega, ↓reduceIte]
      omega
    exact Prod.ext hlast (by rw [hlast, hidx]; omega)
  · intro w hw
    obtain ⟨t, ht, hweq⟩ := EF.AvA_mid_eq_formA n w hw.1 hw.2.1 hw.2.2
    set k := w.getD n 0
    have hk1 : 2 ≤ k := hw.2.1
    have hk2 : k ≤ n - 1 := hw.2.2
    have hnd := (EF.perm_facts (n + 1) w hw.1.1.1).2.1
    have hlen := (EF.perm_facts (n + 1) w hw.1.1.1).1
    have hidx : w.idxOf (k + 2) = 2 + t := by
      apply EF.idx_unique w hnd (k + 2) (2 + t) (by omega)
      rw [hweq, EF.formA_getD n k t (2 + t) hk1 hk2 ht (by omega)]
      simp only [show 2 + t ≠ 0 by omega, show 2 + t ≠ 1 by omega, lt_irrefl,
        show 2 + t < 2 + t + (n - k) by omega, ↓reduceIte]
      omega
    simp [hidx, ← hweq]

theorem EF.AvA_step (n : ℕ) (hn : 1 ≤ n) :
    (EF.AvA (n + 1)).ncard = 2 * (EF.AvA n).ncard + Nat.choose (n - 1) 2 := by
  have hfin := EF.AvA_finite (n + 1)
  rw [EF.ncard_split (EF.AvA (n + 1)) (fun w => w.getD n 0 = n + 1) hfin]
  rw [EF.AvA_end_top_ncard n]
  have hfin2 : {w ∈ EF.AvA (n + 1) | ¬ w.getD n 0 = n + 1}.Finite := hfin.subset (fun _ h => h.1)
  rw [EF.ncard_split _ (fun w => w.getD n 0 = n) hfin2]
  have heq_pred : {w ∈ {w ∈ EF.AvA (n + 1) | ¬ w.getD n 0 = n + 1} | w.getD n 0 = n} =
      {w ∈ EF.AvA (n + 1) | w.getD n 0 = n} := by
    ext w; simp only [Set.mem_setOf_eq]; constructor
    · rintro ⟨⟨hw, _⟩, h⟩; exact ⟨hw, h⟩
    · rintro ⟨hw, h⟩; exact ⟨⟨hw, by omega⟩, h⟩
  rw [heq_pred, EF.AvA_end_pred_ncard n hn]
  have heq_mid : {w ∈ {w ∈ EF.AvA (n + 1) | ¬ w.getD n 0 = n + 1} | ¬ w.getD n 0 = n} =
      {w ∈ EF.AvA (n + 1) | 2 ≤ w.getD n 0 ∧ w.getD n 0 ≤ n - 1} := by
    ext w; simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hw, h1⟩, h2⟩
      obtain ⟨hlen, hnd, hmem⟩ := EF.perm_facts (n + 1) w hw.1.1
      have hmn := (hmem (w.getD n 0)).mp (EF.g_mem w n (by omega))
      have hne1 : w.getD n 0 ≠ 1 := by
        intro h1'
        by_cases hn2 : n = 1
        · omega
        · rcases EF.one_pos (n + 1) w (by omega) hw.1.1 hw.1.2.1 hw.1.2.2 with h0 | h1''
          · have := EF.g_inj w hnd n 0 (by omega) (by omega) (h1'.trans h0.symm); omega
          · have := EF.g_inj w hnd n 1 (by omega) (by omega) (h1'.trans h1''.symm); omega
      exact ⟨hw, by omega, by omega⟩
    · rintro ⟨hw, h1, h2⟩
      exact ⟨⟨hw, by omega⟩, by omega⟩
  rw [heq_mid, EF.AvA_mid_ncard n]
  omega

theorem EF.AvA_base : (EF.AvA 1).ncard = 1 := by
  have heq : EF.AvA 1 = {[1]} := by
    ext w
    simp only [EF.AvA, EF.Good, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hp, _, _⟩, _⟩
      exact List.perm_singleton.mp hp
    · rintro rfl
      refine ⟨⟨List.Perm.refl _, ?_, ?_⟩, ?_⟩
      · intro i j hij hj; simp at hj; omega
      · rintro ⟨a, b, c, hab, hbc, hc, _⟩; simp at hc; omega
      · rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, he, _⟩; simp at he; omega
  rw [heq, Set.ncard_singleton]

theorem EF.choose_two_bound (n : ℕ) (hn : 1 ≤ n) : Nat.choose n 2 + 1 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have ih' := ih (by omega)
      have h1 : Nat.choose (m + 1 + 1) 2 = Nat.choose (m + 1) 2 + (m + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; exact Nat.add_comm _ _
      have h2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
      have h3 : m + 1 ≤ 2 ^ (m + 1) := by
        clear ih ih' h1 h2
        induction m with
        | zero => simp
        | succ k ihk =>
          have : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
          omega
      omega

theorem EF.AvA_ncard (n : ℕ) (hn : 1 ≤ n) :
    (EF.AvA n).ncard = 2 ^ n - Nat.choose n 2 - 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp [EF.AvA_base]
    · rw [EF.AvA_step (m + 1) (by omega), ih (by omega)]
      have hb1 := EF.choose_two_bound (m + 1) (by omega)
      have hb2 := EF.choose_two_bound (m + 1 + 1) (by omega)
      have hc1 : Nat.choose (m + 1 + 1) 2 = Nat.choose (m + 1) 2 + (m + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; exact Nat.add_comm _ _
      have hc2 : Nat.choose (m + 1) 2 = Nat.choose m 2 + m := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; exact Nat.add_comm _ _
      have hsub : m + 1 - 1 = m := by omega
      have hp2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
      rw [hsub]
      omega

def EF.Sset (n : ℕ) : Set (List ℕ) :=
  {w | w ∈ EF.AvB n ∧ w.getD 0 0 ≠ 1}

def EF.Tset (n : ℕ) : Set (List ℕ) :=
  {w | w ∈ EF.Sset n ∧ w.getD (n - 1) 0 ≠ n}

def EF.Nset (n : ℕ) : Set (List ℕ) :=
  {w | w ∈ EF.Tset n ∧ w.getD 2 0 ≠ 2}

lemma EF.Sset_finite (n : ℕ) : (EF.Sset n).Finite :=
  (EF.AvB_finite n).subset (fun _ hw => hw.1)

lemma EF.Tset_finite (n : ℕ) : (EF.Tset n).Finite :=
  (EF.Sset_finite n).subset (fun _ hw => hw.1)

lemma EF.Nset_finite (n : ℕ) : (EF.Nset n).Finite :=
  (EF.Tset_finite n).subset (fun _ hw => hw.1)

lemma EF.range'_map_succ (s k : ℕ) :
    (List.range' s k).map (· + 1) = List.range' (s + 1) k := by
  induction k generalizing s with
  | zero => simp
  | succ k ih => simp [List.range'_succ, ih]

lemma EF.range'_map_pred (s k : ℕ) :
    (List.range' (s + 1) k).map (· - 1) = List.range' s k := by
  induction k generalizing s with
  | zero => simp
  | succ k ih => simp [List.range'_succ, ih]

def EF.prependOne (u : List ℕ) : List ℕ :=
  1 :: u.map (· + 1)

def EF.unprependOne (w : List ℕ) : List ℕ :=
  w.tail.map (· - 1)

lemma EF.prependOne_getD (u : List ℕ) (i : ℕ) (hi : i < u.length + 1) :
    (EF.prependOne u).getD i 0 = if i = 0 then 1 else u.getD (i - 1) 0 + 1 := by
  cases i with
  | zero => simp [EF.prependOne]
  | succ i' =>
    have hi' : i' < u.length := by omega
    simp [EF.prependOne, List.getD_eq_getElem?_getD, hi']

lemma EF.unprependOne_getD (w : List ℕ) (i : ℕ) (hi : i + 1 < w.length) :
    (EF.unprependOne w).getD i 0 = w.getD (i + 1) 0 - 1 := by
  cases w with
  | nil => simp at hi
  | cons a t =>
    simp only [List.length_cons] at hi
    have hi' : i < t.length := by omega
    simp [EF.unprependOne, List.getD_eq_getElem?_getD, hi']

lemma EF.prependOne_mem_AvB {n : ℕ} (hn : 1 ≤ n) {u : List ℕ} (hu : u ∈ EF.AvB n) :
    EF.prependOne u ∈ EF.AvB (n + 1) := by
  have hf := EF.perm_facts n u hu.1.1
  have hlen : (EF.prependOne u).length = n + 1 := by simp [EF.prependOne, hf.1]
  have hperm : (EF.prependOne u).Perm (List.range' 1 (n + 1)) := by
    unfold EF.prependOne
    rw [List.range'_succ, ← EF.range'_map_succ 1 n]
    exact (hu.1.1.map (· + 1)).cons 1
  have hfish : EggeFishburnFiveLetter.isFishburn (EF.prependOne u) := by
    intro i j hij hjl ⟨heq, hlt⟩
    rw [hlen] at hjl
    have hgi := EF.prependOne_getD u i (by omega)
    have hgi1 := EF.prependOne_getD u (i + 1) (by omega)
    have hgj := EF.prependOne_getD u j (by omega)
    rw [hgi, hgj] at heq; rw [hgj, hgi1] at hlt
    cases i with
    | zero =>
      simp only [↓reduceIte, show j ≠ 0 by omega] at heq; omega
    | succ i' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show j ≠ 0 by omega, Nat.add_sub_cancel] at heq hlt
      exact hu.1.2.1 i' (j - 1) (by omega) (by omega) ⟨by omega, by omega⟩
  have h321 : ¬ EF.Has321 (EF.prependOne u) := by
    rintro ⟨a, b, c, hab, hbc, hcl, h1, h2⟩
    rw [hlen] at hcl
    have hga := EF.prependOne_getD u a (by omega)
    have hgb := EF.prependOne_getD u b (by omega)
    have hgc := EF.prependOne_getD u c (by omega)
    rw [hga, hgb] at h2; rw [hgb, hgc] at h1
    cases a with
    | zero =>
      simp only [↓reduceIte] at h2
      split_ifs at h2 <;> omega
    | succ a' =>
      have hb0 : b ≠ 0 := by omega
      have hc0 : c ≠ 0 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hb0, hc0] at h1 h2
      exact hu.1.2.2 ⟨a', b - 1, c - 1, by omega, by omega, by omega, by omega, by omega⟩
  have h21354 : ¬ EF.Has21354 (EF.prependOne u) := by
    rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, hel, h1, h2, h3, h4⟩
    rw [hlen] at hel
    have hga := EF.prependOne_getD u a (by omega)
    have hgb := EF.prependOne_getD u b (by omega)
    have hgc := EF.prependOne_getD u c (by omega)
    have hgd := EF.prependOne_getD u d (by omega)
    have hge := EF.prependOne_getD u e (by omega)
    rw [hgb, hga] at h1; rw [hga, hgc] at h2; rw [hgc, hge] at h3; rw [hge, hgd] at h4
    cases a with
    | zero =>
      simp only [↓reduceIte] at h1
      split_ifs at h1 <;> omega
    | succ a' =>
      have hb0 : b ≠ 0 := by omega
      have hc0 : c ≠ 0 := by omega
      have hd0 : d ≠ 0 := by omega
      have he0 : e ≠ 0 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hb0, hc0, hd0, he0] at h1 h2 h3 h4
      exact hu.2 ⟨a', b - 1, c - 1, d - 1, e - 1,
        by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩
  exact ⟨⟨hperm, hfish, h321⟩, h21354⟩

lemma EF.unprependOne_mem_AvB {n : ℕ} (hn : 1 ≤ n) {w : List ℕ}
    (hw : w ∈ EF.AvB (n + 1)) (h0 : w.getD 0 0 = 1) :
    EF.unprependOne w ∈ EF.AvB n := by
  have hf := EF.perm_facts (n + 1) w hw.1.1
  have hcons : w = 1 :: w.tail := by
    cases w with
    | nil => simp at hf
    | cons a t => simp at h0; subst h0; rfl
  have hlen : (EF.unprependOne w).length = n := by
    simp [EF.unprependOne, List.length_tail, hf.1]
  have hge2 : ∀ i, i < n → 2 ≤ w.getD (i + 1) 0 := by
    intro i hi
    have h1 := ((hf.2.2 _).mp (EF.g_mem w (i + 1) (by omega))).1
    have hne : w.getD (i + 1) 0 ≠ 1 := by
      intro h
      have := EF.g_inj w hf.2.1 (i + 1) 0 (by omega) (by omega) (by omega)
      omega
    omega
  have hperm : (EF.unprependOne w).Perm (List.range' 1 n) := by
    unfold EF.unprependOne
    have hp : (1 :: w.tail).Perm (1 :: List.range' 2 n) := by
      have hr : List.range' 1 (n + 1) = 1 :: List.range' 2 n := List.range'_succ
      rw [← hcons, ← hr]; exact hw.1.1
    have hpt : w.tail.Perm (List.range' 2 n) := (List.perm_cons 1).mp hp
    rw [← EF.range'_map_pred 1 n]
    exact hpt.map (· - 1)
  have hfish : EggeFishburnFiveLetter.isFishburn (EF.unprependOne w) := by
    intro i j hij hjl ⟨heq, hlt⟩
    rw [hlen] at hjl
    rw [EF.unprependOne_getD w i (by omega), EF.unprependOne_getD w j (by omega)] at heq
    rw [EF.unprependOne_getD w j (by omega), EF.unprependOne_getD w (i + 1) (by omega)] at hlt
    have hgi := hge2 i (by omega)
    have hgi1 := hge2 (i + 1) (by omega)
    have hgj := hge2 j (by omega)
    exact hw.1.2.1 (i + 1) (j + 1) (by omega) (by omega) ⟨by omega, by omega⟩
  have h321 : ¬ EF.Has321 (EF.unprependOne w) := by
    rintro ⟨a, b, c, hab, hbc, hcl, h1, h2⟩
    rw [hlen] at hcl
    rw [EF.unprependOne_getD w c (by omega), EF.unprependOne_getD w b (by omega)] at h1
    rw [EF.unprependOne_getD w b (by omega), EF.unprependOne_getD w a (by omega)] at h2
    have ha := hge2 a (by omega); have hb := hge2 b (by omega); have hc := hge2 c (by omega)
    exact hw.1.2.2 ⟨a + 1, b + 1, c + 1, by omega, by omega, by omega, by omega, by omega⟩
  have h21354 : ¬ EF.Has21354 (EF.unprependOne w) := by
    rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, hel, h1, h2, h3, h4⟩
    rw [hlen] at hel
    rw [EF.unprependOne_getD w b (by omega), EF.unprependOne_getD w a (by omega)] at h1
    rw [EF.unprependOne_getD w a (by omega), EF.unprependOne_getD w c (by omega)] at h2
    rw [EF.unprependOne_getD w c (by omega), EF.unprependOne_getD w e (by omega)] at h3
    rw [EF.unprependOne_getD w e (by omega), EF.unprependOne_getD w d (by omega)] at h4
    have ha := hge2 a (by omega); have hb := hge2 b (by omega); have hc := hge2 c (by omega)
    have hd := hge2 d (by omega); have he := hge2 e (by omega)
    exact hw.2 ⟨a + 1, b + 1, c + 1, d + 1, e + 1,
      by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  exact ⟨⟨hperm, hfish, h321⟩, h21354⟩

lemma EF.AvB_head_one_ncard (n : ℕ) (hn : 1 ≤ n) :
    {w | w ∈ EF.AvB (n + 1) ∧ w.getD 0 0 = 1}.ncard = (EF.AvB n).ncard := by
  symm
  refine EF.ncard_bij (EF.AvB n) {w | w ∈ EF.AvB (n + 1) ∧ w.getD 0 0 = 1}
    (EF.AvB_finite n) EF.prependOne EF.unprependOne ?_ ?_ ?_ ?_
  · intro u hu
    exact ⟨EF.prependOne_mem_AvB hn hu, by simp [EF.prependOne]⟩
  · intro w hw
    exact EF.unprependOne_mem_AvB hn hw.1 hw.2
  · intro u _
    simp only [EF.prependOne, EF.unprependOne, List.tail_cons, List.map_map]
    conv_rhs => rw [← List.map_id u]
    apply List.map_congr_left; intro x _; dsimp
  · intro w hw
    have hf := EF.perm_facts (n + 1) w hw.1.1.1
    cases w with
    | nil => simp at hf
    | cons a t =>
      have ha : a = 1 := by simpa using hw.2
      subst ha
      simp only [EF.prependOne, EF.unprependOne, List.tail_cons, List.map_map, List.cons.injEq,
        true_and]
      conv_rhs => rw [← List.map_id t]
      apply List.map_congr_left
      intro x hx
      have hmem : x ∈ List.range' 1 (n + 1) := hw.1.1.1.subset (List.mem_cons_of_mem 1 hx)
      rw [List.mem_range'] at hmem
      have hne : x ≠ 1 := by
        intro hx1; subst hx1
        exact (List.nodup_cons.mp hf.2.1).1 hx
      dsimp; omega

lemma EF.AvB_step (n : ℕ) (hn : 1 ≤ n) :
    (EF.AvB (n + 1)).ncard = (EF.AvB n).ncard + (EF.Sset (n + 1)).ncard := by
  have h := EF.ncard_split (EF.AvB (n + 1)) (fun w => w.getD 0 0 = 1) (EF.AvB_finite (n + 1))
  rw [EF.AvB_head_one_ncard n hn] at h
  exact h

lemma EF.Sset_end_top_ncard (n : ℕ) (hn : 2 ≤ n) :
    {w | w ∈ EF.Sset (n + 1) ∧ w.getD n 0 = n + 1}.ncard = (EF.Sset n).ncard := by
  symm
  refine EF.ncard_bij (EF.Sset n) {w | w ∈ EF.Sset (n + 1) ∧ w.getD n 0 = n + 1}
    (EF.Sset_finite n) (fun u => u ++ [n + 1]) List.dropLast ?_ ?_ ?_ ?_
  · intro u hu
    have hlen := (EF.perm_facts n u hu.1.1.1).1
    refine ⟨⟨⟨EF.append_top_good n u hu.1.1, EF.append_top_no21354 n u hu.1.1.1 hu.1.2⟩, ?_⟩, ?_⟩
    · rw [EF.getD_append_left u [n + 1] 0 (by omega)]; exact hu.2
    · rw [EF.getD_append_right u [n + 1] n (by omega) (by simp [hlen])]; simp [hlen]
  · intro w hw
    have hlen := (EF.perm_facts (n + 1) w hw.1.1.1.1).1
    refine ⟨⟨EF.dropLast_top_good n w hw.1.1.1 hw.2, EF.dropLast_no21354 w hw.1.1.2⟩, ?_⟩
    rw [EF.dropLast_getD w 0 (by simp [hlen]; omega)]; exact hw.1.2
  · intro u _
    simp [List.dropLast_append_of_ne_nil]
  · intro w hw
    have hlen := (EF.perm_facts (n + 1) w hw.1.1.1.1).1
    have hne : w ≠ [] := by intro h; simp [h] at hlen
    have hlast : w.getLast hne = n + 1 := by
      have h2 := hw.2
      rw [List.getLast_eq_getElem]
      have hget : w.getD n 0 = w[n]'(by omega) := EF.g_eq w n (by omega)
      have hidx : w.length - 1 = n := by omega
      simp only [hidx, ← hget, h2]
    rw [← hlast]
    exact List.dropLast_append_getLast hne

lemma EF.Sset_step (n : ℕ) (hn : 2 ≤ n) :
    (EF.Sset (n + 1)).ncard = (EF.Sset n).ncard + (EF.Tset (n + 1)).ncard := by
  have h := EF.ncard_split (EF.Sset (n + 1)) (fun w => w.getD n 0 = n + 1) (EF.Sset_finite (n + 1))
  rw [EF.Sset_end_top_ncard n hn] at h
  exact h

def EF.insTwo (u : List ℕ) : List ℕ :=
  (u.getD 0 0 + 1) :: 1 :: 2 :: (u.drop 2).map (· + 1)

def EF.remTwo (w : List ℕ) : List ℕ :=
  (w.getD 0 0 - 1) :: 1 :: (w.drop 3).map (· - 1)

lemma EF.insTwo_getD (u : List ℕ) (i : ℕ) (hi : i < u.length + 1) (hlen2 : 2 ≤ u.length) :
    (EF.insTwo u).getD i 0 =
      if i = 0 then u.getD 0 0 + 1
      else if i = 1 then 1
      else if i = 2 then 2
      else u.getD (i - 1) 0 + 1 := by
  match i with
  | 0 => simp [EF.insTwo]
  | 1 => simp [EF.insTwo]
  | 2 => simp [EF.insTwo]
  | i' + 3 =>
    have hi' : i' < (u.drop 2).length := by simp; omega
    simp only [EF.insTwo, List.getD_cons_succ, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      and_false, ↓reduceIte, show i' + 3 ≠ 1 by omega, show i' + 3 ≠ 2 by omega,
      show i' + 3 - 1 = i' + 2 by omega]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop,
      show 2 + i' = i' + 2 by omega, List.getElem?_eq_getElem (show i' + 2 < u.length by omega),
      Option.map_some, Option.getD_some]

lemma EF.remTwo_getD (w : List ℕ) (i : ℕ) (hi : i + 1 < w.length) (hlen3 : 3 ≤ w.length) :
    (EF.remTwo w).getD i 0 =
      if i = 0 then w.getD 0 0 - 1
      else if i = 1 then 1
      else w.getD (i + 1) 0 - 1 := by
  match i with
  | 0 => simp [EF.remTwo]
  | 1 => simp [EF.remTwo]
  | i' + 2 =>
    have hi' : i' < (w.drop 3).length := by simp; omega
    simp only [EF.remTwo, List.getD_cons_succ, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      and_false, ↓reduceIte, show i' + 2 ≠ 1 by omega]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop,
      show 3 + i' = i' + 3 by omega, show i' + 2 + 1 = i' + 3 by omega,
      List.getElem?_eq_getElem (show i' + 3 < w.length by omega),
      Option.map_some, Option.getD_some]

lemma EF.insTwo_mem_Tset {n : ℕ} (hn : 3 ≤ n) {u : List ℕ} (hu : u ∈ EF.Tset n) :
    EF.insTwo u ∈ EF.Tset (n + 1) := by
  have hf := EF.perm_facts n u hu.1.1.1.1
  have hu1 : u.getD 1 0 = 1 := by
    have := EF.one_pos n u (by omega) hu.1.1.1.1 hu.1.1.1.2.1 hu.1.1.1.2.2
    rcases this with h | h
    · exact absurd h hu.1.2
    · exact h
  have hge2 : ∀ i, i < n → i ≠ 1 → 2 ≤ u.getD i 0 := by
    intro i hi hne1
    have h1 := ((hf.2.2 _).mp (EF.g_mem u i (by omega))).1
    have hne : u.getD i 0 ≠ 1 := by
      intro h
      exact hne1 (EF.g_inj u hf.2.1 i 1 (by omega) (by omega) (by omega))
    omega
  have hlen : (EF.insTwo u).length = n + 1 := by
    simp [EF.insTwo, hf.1]; omega
  have hu_eq : u = u.getD 0 0 :: 1 :: u.drop 2 := by
    rcases u with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hf; omega
    · simp at hf; omega
    · simp at hu1; subst hu1; rfl
  have hperm : (EF.insTwo u).Perm (List.range' 1 (n + 1)) := by
    unfold EF.insTwo
    have hp1 : (1 :: u.getD 0 0 :: u.drop 2).Perm (1 :: List.range' 2 (n - 1)) := by
      have hswap : (1 :: u.getD 0 0 :: u.drop 2).Perm u := by
        rw [hu_eq]; exact List.Perm.swap _ _ _
      have hr : List.range' 1 n = 1 :: List.range' 2 (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, List.range'_succ]
      rw [← hr]
      exact hswap.trans hu.1.1.1.1
    have hp2 : (u.getD 0 0 :: u.drop 2).Perm (List.range' 2 (n - 1)) := (List.perm_cons 1).mp hp1
    have hp3 : ((u.getD 0 0 + 1) :: (u.drop 2).map (· + 1)).Perm (List.range' 3 (n - 1)) := by
      rw [← EF.range'_map_succ 2 (n - 1)]
      exact hp2.map (· + 1)
    have hr2 : List.range' 1 (n + 1) = 1 :: 2 :: List.range' 3 (n - 1) := by
      conv_lhs => rw [show n + 1 = (n - 1) + 1 + 1 by omega, List.range'_succ, List.range'_succ]
    rw [hr2]
    have hsw : ((u.getD 0 0 + 1) :: 1 :: 2 :: (u.drop 2).map (· + 1)).Perm
        (1 :: 2 :: (u.getD 0 0 + 1) :: (u.drop 2).map (· + 1)) :=
      (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons 1)
    exact hsw.trans ((hp3.cons 2).cons 1)
  have hfish : EggeFishburnFiveLetter.isFishburn (EF.insTwo u) := by
    intro i j hij hjl ⟨heq, hlt⟩
    rw [hlen] at hjl
    have hgi := EF.insTwo_getD u i (by omega) (by omega)
    have hgi1 := EF.insTwo_getD u (i + 1) (by omega) (by omega)
    have hgj := EF.insTwo_getD u j (by omega) (by omega)
    rw [hgi, hgj] at heq; rw [hgj, hgi1] at hlt
    match j with
    | 0 => omega
    | 1 => omega
    | 2 =>
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        show (0 : ℕ) + 1 ≠ 0 by omega, show (0 : ℕ) + 1 = 1 from rfl, ↓reduceIte] at hlt
      omega
    | j' + 3 =>
      have hjv := hge2 (j' + 2) (by omega) (by omega)
      simp only [show j' + 3 ≠ 0 by omega, show j' + 3 ≠ 1 by omega, show j' + 3 ≠ 2 by omega,
        show j' + 3 - 1 = j' + 2 by omega, ↓reduceIte] at heq hlt
      match i with
      | 0 => simp only [show (0 : ℕ) + 1 ≠ 0 by omega, show (0 : ℕ) + 1 = 1 from rfl, ↓reduceIte] at hlt; omega
      | 1 => simp only [Nat.one_ne_zero, ↓reduceIte] at heq; omega
      | 2 => simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at heq; omega
      | i' + 3 =>
        simp only [show i' + 3 ≠ 0 by omega, show i' + 3 ≠ 1 by omega, show i' + 3 ≠ 2 by omega,
          show i' + 3 + 1 ≠ 0 by omega, show i' + 3 + 1 ≠ 1 by omega, show i' + 3 + 1 ≠ 2 by omega,
          show i' + 3 - 1 = i' + 2 by omega, show i' + 3 + 1 - 1 = i' + 2 + 1 by omega, ↓reduceIte] at heq hlt
        exact hu.1.1.1.2.1 (i' + 2) (j' + 2) (by omega) (by omega) ⟨by omega, by omega⟩
  have h321 : ¬ EF.Has321 (EF.insTwo u) := by
    rintro ⟨a, b, c, hab, hbc, hcl, h1, h2⟩
    rw [hlen] at hcl
    have hga := EF.insTwo_getD u a (by omega) (by omega)
    have hgb := EF.insTwo_getD u b (by omega) (by omega)
    have hgc := EF.insTwo_getD u c (by omega) (by omega)
    rw [hgb, hgc] at h1; rw [hga, hgb] at h2
    have hge3 : ∀ x, 3 ≤ x → x < n + 1 → 3 ≤ u.getD (x - 1) 0 + 1 := by
      intro x hx1 hx2; have := hge2 (x - 1) (by omega) (by omega); omega
    by_cases hb3 : 3 ≤ b
    · have hc3 : 3 ≤ c := by omega
      have hcv := hge3 c hc3 (by omega)
      simp only [show b ≠ 0 by omega, show b ≠ 1 by omega, show b ≠ 2 by omega,
        show c ≠ 0 by omega, show c ≠ 1 by omega, show c ≠ 2 by omega, ↓reduceIte] at h1 h2
      match a with
      | 0 =>
        simp only [↓reduceIte] at h2
        exact hu.1.1.1.2.2 ⟨0, b - 1, c - 1, by omega, by omega, by omega, by omega, by omega⟩
      | 1 => simp only [Nat.one_ne_zero, ↓reduceIte] at h2; omega
      | 2 => simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at h2; omega
      | a' + 3 =>
        simp only [show a' + 3 ≠ 0 by omega, show a' + 3 ≠ 1 by omega, show a' + 3 ≠ 2 by omega,
          show a' + 3 - 1 = a' + 2 by omega, ↓reduceIte] at h2
        exact hu.1.1.1.2.2 ⟨a' + 2, b - 1, c - 1, by omega, by omega, by omega, by omega, by omega⟩
    · match b with
      | 0 => omega
      | 1 =>
        simp only [Nat.one_ne_zero, ↓reduceIte] at h1
        split_ifs at h1 <;> omega
      | 2 =>
        have hc3 : 3 ≤ c := by omega
        have hcv := hge3 c hc3 (by omega)
        simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
          show c ≠ 0 by omega, show c ≠ 1 by omega, show c ≠ 2 by omega] at h1
        omega
      | _ + 3 => omega
  have h21354 : ¬ EF.Has21354 (EF.insTwo u) := by
    rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, hel, h1, h2, h3, h4⟩
    rw [hlen] at hel
    have hga := EF.insTwo_getD u a (by omega) (by omega)
    have hgb := EF.insTwo_getD u b (by omega) (by omega)
    have hgc := EF.insTwo_getD u c (by omega) (by omega)
    have hgd := EF.insTwo_getD u d (by omega) (by omega)
    have hge := EF.insTwo_getD u e (by omega) (by omega)
    rw [hgb, hga] at h1; rw [hga, hgc] at h2; rw [hgc, hge] at h3; rw [hge, hgd] at h4
    have hge3 : ∀ x, 3 ≤ x → x < n + 1 → 3 ≤ u.getD (x - 1) 0 + 1 := by
      intro x hx1 hx2; have := hge2 (x - 1) (by omega) (by omega); omega
    have hc3 : 3 ≤ c := by
      by_contra hlt; push Not at hlt
      match c with
      | 0 => omega
      | 1 => omega
      | 2 =>
        simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at h2
        split_ifs at h1 h2 <;> omega
      | _ + 3 => omega
    have hd3 : 3 ≤ d := by omega
    have he3 : 3 ≤ e := by omega
    simp only [show c ≠ 0 by omega, show c ≠ 1 by omega, show c ≠ 2 by omega,
      show d ≠ 0 by omega, show d ≠ 1 by omega, show d ≠ 2 by omega,
      show e ≠ 0 by omega, show e ≠ 1 by omega, show e ≠ 2 by omega, ↓reduceIte] at h2 h3 h4
    have hu0 := hge2 0 (by omega) (by omega)
    match a with
    | 0 =>
      simp only [↓reduceIte] at h1 h2
      match b with
      | 0 => omega
      | 1 =>
        exact hu.1.1.2 ⟨0, 1, c - 1, d - 1, e - 1,
          by omega, by omega, by omega, by omega, by omega,
          by rw [hu1]; omega, by omega, by omega, by omega⟩
      | 2 =>
        exact hu.1.1.2 ⟨0, 1, c - 1, d - 1, e - 1,
          by omega, by omega, by omega, by omega, by omega,
          by rw [hu1]; omega, by omega, by omega, by omega⟩
      | b' + 3 =>
        simp only [show b' + 3 ≠ 0 by omega, show b' + 3 ≠ 1 by omega, show b' + 3 ≠ 2 by omega,
          show b' + 3 - 1 = b' + 2 by omega, ↓reduceIte] at h1
        exact hu.1.1.2 ⟨0, b' + 2, c - 1, d - 1, e - 1,
          by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega⟩
    | 1 =>
      simp only [Nat.one_ne_zero, ↓reduceIte] at h1
      split_ifs at h1 <;> omega
    | 2 =>
      have hb3 : 3 ≤ b := by omega
      have hbv := hge3 b hb3 (by omega)
      simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
        show b ≠ 0 by omega, show b ≠ 1 by omega, show b ≠ 2 by omega] at h1
      omega
    | a' + 3 =>
      have hb3 : 3 ≤ b := by omega
      simp only [show a' + 3 ≠ 0 by omega, show a' + 3 ≠ 1 by omega, show a' + 3 ≠ 2 by omega,
        show a' + 3 - 1 = a' + 2 by omega,
        show b ≠ 0 by omega, show b ≠ 1 by omega, show b ≠ 2 by omega, ↓reduceIte] at h1 h2
      exact hu.1.1.2 ⟨a' + 2, b - 1, c - 1, d - 1, e - 1,
        by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩
  refine ⟨⟨⟨⟨hperm, hfish, h321⟩, h21354⟩, ?_⟩, ?_⟩
  · simp only [EF.insTwo, List.getD_cons_zero]; have := hge2 0 (by omega) (by omega); omega
  · have hlast := EF.insTwo_getD u n (by omega) (by omega)
    simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, ↓reduceIte] at hlast
    rw [show n + 1 - 1 = n by omega, hlast]
    have := hu.2
    omega

lemma EF.remTwo_mem_Tset {n : ℕ} (hn : 3 ≤ n) {w : List ℕ}
    (hw : w ∈ EF.Tset (n + 1)) (h2 : w.getD 2 0 = 2) :
    EF.remTwo w ∈ EF.Tset n := by
  have hf := EF.perm_facts (n + 1) w hw.1.1.1.1
  have hw1 : w.getD 1 0 = 1 := by
    have := EF.one_pos (n + 1) w (by omega) hw.1.1.1.1 hw.1.1.1.2.1 hw.1.1.1.2.2
    rcases this with h | h
    · exact absurd h hw.1.2
    · exact h
  have hge3 : ∀ i, i < n + 1 → i ≠ 1 → i ≠ 2 → 3 ≤ w.getD i 0 := by
    intro i hi hne1 hne2
    have h1 := ((hf.2.2 _).mp (EF.g_mem w i (by omega))).1
    have hne_1 : w.getD i 0 ≠ 1 := by
      intro h; exact hne1 (EF.g_inj w hf.2.1 i 1 (by omega) (by omega) (by omega))
    have hne_2 : w.getD i 0 ≠ 2 := by
      intro h; exact hne2 (EF.g_inj w hf.2.1 i 2 (by omega) (by omega) (by omega))
    omega
  have hlen : (EF.remTwo w).length = n := by
    simp [EF.remTwo, hf.1]; omega
  have hw_eq : w = w.getD 0 0 :: 1 :: 2 :: w.drop 3 := by
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp at hf
    · simp at hf; omega
    · simp at hf; omega
    · simp at hw1 h2; subst hw1 h2; rfl
  have hperm : (EF.remTwo w).Perm (List.range' 1 n) := by
    unfold EF.remTwo
    have hp0 : (1 :: 2 :: w.getD 0 0 :: w.drop 3).Perm (1 :: 2 :: List.range' 3 (n - 1)) := by
      have hsw : (1 :: 2 :: w.getD 0 0 :: w.drop 3).Perm w := by
        rw [hw_eq]
        exact ((List.Perm.swap _ _ _).cons 1).trans (List.Perm.swap _ _ _)
      have hr : List.range' 1 (n + 1) = 1 :: 2 :: List.range' 3 (n - 1) := by
        conv_lhs => rw [show n + 1 = (n - 1) + 1 + 1 by omega, List.range'_succ, List.range'_succ]
      rw [← hr]
      exact hsw.trans hw.1.1.1.1
    have hp1 : (w.getD 0 0 :: w.drop 3).Perm (List.range' 3 (n - 1)) :=
      (List.perm_cons 2).mp ((List.perm_cons 1).mp hp0)
    have hp2 : ((w.getD 0 0 - 1) :: (w.drop 3).map (· - 1)).Perm (List.range' 2 (n - 1)) := by
      rw [← EF.range'_map_pred 2 (n - 1)]
      exact hp1.map (· - 1)
    have hr2 : List.range' 1 n = 1 :: List.range' 2 (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, List.range'_succ]
    rw [hr2]
    exact (List.Perm.swap _ _ _).trans (hp2.cons 1)
  have hfish : EggeFishburnFiveLetter.isFishburn (EF.remTwo w) := by
    intro i j hij hjl ⟨heq, hlt⟩
    rw [hlen] at hjl
    have hgi := EF.remTwo_getD w i (by omega) (by omega)
    have hgi1 := EF.remTwo_getD w (i + 1) (by omega) (by omega)
    have hgj := EF.remTwo_getD w j (by omega) (by omega)
    rw [hgi, hgj] at heq; rw [hgj, hgi1] at hlt
    have hj2 : 2 ≤ j := by omega
    have hj3 := hge3 (j + 1) (by omega) (by omega) (by omega)
    simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte] at heq hlt
    match i with
    | 0 => simp only [show (0 : ℕ) + 1 ≠ 0 by omega, show (0 : ℕ) + 1 = 1 from rfl, ↓reduceIte] at hlt; omega
    | 1 => simp only [Nat.one_ne_zero, ↓reduceIte] at heq; omega
    | i' + 2 =>
      have hi3 := hge3 (i' + 3) (by omega) (by omega) (by omega)
      have hi4 := hge3 (i' + 4) (by omega) (by omega) (by omega)
      simp only [show i' + 2 ≠ 0 by omega, show i' + 2 ≠ 1 by omega,
        show i' + 2 + 1 ≠ 0 by omega, show i' + 2 + 1 ≠ 1 by omega,
        show i' + 2 + 1 = i' + 3 by omega, ↓reduceIte] at heq hlt
      exact hw.1.1.1.2.1 (i' + 3) (j + 1) (by omega) (by omega) ⟨by omega, by omega⟩
  have h321 : ¬ EF.Has321 (EF.remTwo w) := by
    rintro ⟨a, b, c, hab, hbc, hcl, h1, h2⟩
    rw [hlen] at hcl
    have hga := EF.remTwo_getD w a (by omega) (by omega)
    have hgb := EF.remTwo_getD w b (by omega) (by omega)
    have hgc := EF.remTwo_getD w c (by omega) (by omega)
    rw [hgb, hgc] at h1; rw [hga, hgb] at h2
    have hb2 : 2 ≤ b := by
      match b with
      | 0 => omega
      | 1 =>
        simp only [Nat.one_ne_zero, ↓reduceIte] at h1
        have hc3 := hge3 (c + 1) (by omega) (by omega) (by omega)
        simp only [show c ≠ 0 by omega, show c ≠ 1 by omega, ↓reduceIte] at h1; omega
      | _ + 2 => omega
    have hc2 : 2 ≤ c := by omega
    have hb3 := hge3 (b + 1) (by omega) (by omega) (by omega)
    have hc3 := hge3 (c + 1) (by omega) (by omega) (by omega)
    simp only [show b ≠ 0 by omega, show b ≠ 1 by omega,
      show c ≠ 0 by omega, show c ≠ 1 by omega, ↓reduceIte] at h1 h2
    match a with
    | 0 =>
      simp only [↓reduceIte] at h2
      have ha3 := hge3 0 (by omega) (by omega) (by omega)
      exact hw.1.1.1.2.2 ⟨0, b + 1, c + 1, by omega, by omega, by omega, by omega, by omega⟩
    | 1 => simp only [Nat.one_ne_zero, ↓reduceIte] at h2; omega
    | a' + 2 =>
      have ha3 := hge3 (a' + 3) (by omega) (by omega) (by omega)
      simp only [show a' + 2 ≠ 0 by omega, show a' + 2 ≠ 1 by omega,
        show a' + 2 + 1 = a' + 3 by omega, ↓reduceIte] at h2
      exact hw.1.1.1.2.2 ⟨a' + 3, b + 1, c + 1, by omega, by omega, by omega, by omega, by omega⟩
  have h21354 : ¬ EF.Has21354 (EF.remTwo w) := by
    rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, hel, h1, h2, h3, h4⟩
    rw [hlen] at hel
    have hga := EF.remTwo_getD w a (by omega) (by omega)
    have hgb := EF.remTwo_getD w b (by omega) (by omega)
    have hgc := EF.remTwo_getD w c (by omega) (by omega)
    have hgd := EF.remTwo_getD w d (by omega) (by omega)
    have hge := EF.remTwo_getD w e (by omega) (by omega)
    rw [hgb, hga] at h1; rw [hga, hgc] at h2; rw [hgc, hge] at h3; rw [hge, hgd] at h4
    have hc2 : 2 ≤ c := by omega
    have hd2 : 2 ≤ d := by omega
    have he2 : 2 ≤ e := by omega
    have hc3 := hge3 (c + 1) (by omega) (by omega) (by omega)
    have hd3 := hge3 (d + 1) (by omega) (by omega) (by omega)
    have he3 := hge3 (e + 1) (by omega) (by omega) (by omega)
    simp only [show c ≠ 0 by omega, show c ≠ 1 by omega,
      show d ≠ 0 by omega, show d ≠ 1 by omega,
      show e ≠ 0 by omega, show e ≠ 1 by omega, ↓reduceIte] at h2 h3 h4
    match a with
    | 0 =>
      have ha3 := hge3 0 (by omega) (by omega) (by omega)
      simp only [↓reduceIte] at h1 h2
      match b with
      | 0 => omega
      | 1 =>
        exact hw.1.1.2 ⟨0, 1, c + 1, d + 1, e + 1,
          by omega, by omega, by omega, by omega, by omega,
          by rw [hw1]; omega, by omega, by omega, by omega⟩
      | b' + 2 =>
        have hb3 := hge3 (b' + 3) (by omega) (by omega) (by omega)
        simp only [show b' + 2 ≠ 0 by omega, show b' + 2 ≠ 1 by omega,
          show b' + 2 + 1 = b' + 3 by omega, ↓reduceIte] at h1
        exact hw.1.1.2 ⟨0, b' + 3, c + 1, d + 1, e + 1,
          by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega⟩
    | 1 =>
      have hb2 : 2 ≤ b := by omega
      have hb3 := hge3 (b + 1) (by omega) (by omega) (by omega)
      simp only [Nat.one_ne_zero, show b ≠ 0 by omega, show b ≠ 1 by omega, ↓reduceIte] at h1
      omega
    | a' + 2 =>
      have hb2 : 2 ≤ b := by omega
      have ha3 := hge3 (a' + 3) (by omega) (by omega) (by omega)
      have hb3 := hge3 (b + 1) (by omega) (by omega) (by omega)
      simp only [show a' + 2 ≠ 0 by omega, show a' + 2 ≠ 1 by omega,
        show a' + 2 + 1 = a' + 3 by omega,
        show b ≠ 0 by omega, show b ≠ 1 by omega, ↓reduceIte] at h1 h2
      exact hw.1.1.2 ⟨a' + 3, b + 1, c + 1, d + 1, e + 1,
        by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩
  refine ⟨⟨⟨⟨hperm, hfish, h321⟩, h21354⟩, ?_⟩, ?_⟩
  · simp only [EF.remTwo, List.getD_cons_zero]; have := hge3 0 (by omega) (by omega) (by omega); omega
  · have hlast := EF.remTwo_getD w (n - 1) (by omega) (by omega)
    simp only [show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, ↓reduceIte] at hlast
    rw [hlast, show n - 1 + 1 = n by omega]
    have := hw.2
    rw [show n + 1 - 1 = n by omega] at this
    have hn3 := hge3 n (by omega) (by omega) (by omega)
    omega

lemma EF.Tset_pos2_two_ncard (n : ℕ) (hn : 3 ≤ n) :
    {w | w ∈ EF.Tset (n + 1) ∧ w.getD 2 0 = 2}.ncard = (EF.Tset n).ncard := by
  symm
  refine EF.ncard_bij (EF.Tset n) {w | w ∈ EF.Tset (n + 1) ∧ w.getD 2 0 = 2}
    (EF.Tset_finite n) EF.insTwo EF.remTwo ?_ ?_ ?_ ?_
  · intro u hu
    exact ⟨EF.insTwo_mem_Tset hn hu, by simp [EF.insTwo]⟩
  · intro w hw
    exact EF.remTwo_mem_Tset hn hw.1 hw.2
  · intro u hu
    have hf := EF.perm_facts n u hu.1.1.1.1
    have hu1 : u.getD 1 0 = 1 := by
      rcases EF.one_pos n u (by omega) hu.1.1.1.1 hu.1.1.1.2.1 hu.1.1.1.2.2 with h | h
      · exact absurd h hu.1.2
      · exact h
    rcases u with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hf; omega
    · simp at hf; omega
    · simp at hu1; subst hu1
      simp [EF.insTwo, EF.remTwo, List.map_map, Function.comp_def]
  · intro w hw
    have hf := EF.perm_facts (n + 1) w hw.1.1.1.1.1
    have hw1 : w.getD 1 0 = 1 := by
      rcases EF.one_pos (n + 1) w (by omega) hw.1.1.1.1.1 hw.1.1.1.1.2.1 hw.1.1.1.1.2.2 with h | h
      · exact absurd h hw.1.1.2
      · exact h
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp at hf
    · simp at hf; omega
    · simp at hf; omega
    · have hc2 : c = 2 := by simpa using hw.2
      simp only [List.getD_cons_succ, List.getD_cons_zero] at hw1
      subst hw1 hc2
      have ha3 : 3 ≤ a := by
        have h1 := ((hf.2.2 a).mp (by simp)).1
        have hne1 : a ≠ 1 := by simpa using hw.1.1.2
        have hne2 : a ≠ 2 := by
          intro h; subst h
          have := EF.g_inj (2 :: 1 :: 2 :: t) hf.2.1 0 2 (by simp) (by simp) (by simp)
          omega
        omega
      simp only [EF.insTwo, EF.remTwo, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
        List.map_map, List.cons.injEq, and_true, true_and]
      refine ⟨by omega, ?_⟩
      conv_rhs => rw [← List.map_id t]
      apply List.map_congr_left
      intro x hx
      have hmem : x ∈ List.range' 1 (n + 1) :=
        hw.1.1.1.1.1.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
      rw [List.mem_range'] at hmem
      dsimp; omega

lemma EF.Tset_step (n : ℕ) (hn : 3 ≤ n) :
    (EF.Tset (n + 1)).ncard = (EF.Tset n).ncard + (EF.Nset (n + 1)).ncard := by
  have h := EF.ncard_split (EF.Tset (n + 1)) (fun w => w.getD 2 0 = 2) (EF.Tset_finite (n + 1))
  rw [EF.Tset_pos2_two_ncard n hn] at h
  exact h

lemma EF.AvB_one_ncard : (EF.AvB 1).ncard = 1 := by
  have heq : EF.AvB 1 = {[1]} := by
    ext w
    constructor
    · intro hw
      have hf := EF.perm_facts 1 w hw.1.1
      rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp at hf
      · have h1 := (hf.2.2 a).mp (by simp)
        simp; omega
      · simp at hf
    · rintro rfl
      refine ⟨⟨by simp, ?_, ?_⟩, ?_⟩
      · intro i j hij hjl _; simp at hjl; omega
      · rintro ⟨a, b, c, hab, hbc, hcl, _⟩; simp at hcl; omega
      · rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, hel, _⟩; simp at hel; omega
  rw [heq, Set.ncard_singleton]

lemma EF.Sset_two_ncard : (EF.Sset 2).ncard = 1 := by
  have heq : EF.Sset 2 = {[2, 1]} := by
    ext w
    constructor
    · intro hw
      have hf := EF.perm_facts 2 w hw.1.1.1
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
      · simp at hf
      · simp at hf
      · have ha := (hf.2.2 a).mp (by simp)
        have hb := (hf.2.2 b).mp (by simp)
        have hne : a ≠ 1 := by simpa using hw.2
        have hab : a ≠ b := by intro h; subst h; simp at hf
        simp; omega
      · simp at hf
    · rintro rfl
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, by simp⟩
      · rw [show List.range' 1 2 = [1, 2] by rfl]; exact List.Perm.swap 1 2 []
      · intro i j hij hjl _; simp at hjl; omega
      · rintro ⟨a, b, c, hab, hbc, hcl, _⟩; simp at hcl; omega
      · rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, hel, _⟩; simp at hel; omega
  rw [heq, Set.ncard_singleton]

lemma EF.Tset_three_ncard : (EF.Tset 3).ncard = 1 := by
  have heq : EF.Tset 3 = {[3, 1, 2]} := by
    ext w
    constructor
    · intro hw
      have hf := EF.perm_facts 3 w hw.1.1.1.1
      have hw1 : w.getD 1 0 = 1 := by
        rcases EF.one_pos 3 w (by omega) hw.1.1.1.1 hw.1.1.1.2.1 hw.1.1.1.2.2 with h | h
        · exact absurd h hw.1.2
        · exact h
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
      · simp at hf
      · simp at hf
      · simp at hf
      · have hb : b = 1 := by simpa using hw1
        subst hb
        have ha := (hf.2.2 a).mp (by simp)
        have hc := (hf.2.2 c).mp (by simp)
        have hc3 : c ≠ 3 := by simpa using hw.2
        have hac : a ≠ c := by
          intro h; subst h
          have := EF.g_inj [a, 1, a] hf.2.1 0 2 (by simp) (by simp) (by simp)
          omega
        have ha1 : a ≠ 1 := by simpa using hw.1.2
        have hc1 : c ≠ 1 := by
          intro h; subst h
          have := EF.g_inj [a, 1, 1] hf.2.1 1 2 (by simp) (by simp) (by simp)
          omega
        simp; omega
      · simp at hf
    · rintro rfl
      refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, by simp⟩, by simp⟩
      · rw [show List.range' 1 3 = [1, 2, 3] by rfl]
        exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons 1)
      · intro i j hij hjl ⟨heq, hlt⟩
        have hi : i = 0 := by simp at hjl; omega
        have hj : j = 2 := by simp at hjl; omega
        subst hi hj; simp at hlt
      · rintro ⟨a, b, c, hab, hbc, hcl, h1, h2⟩
        have ha : a = 0 := by simp at hcl; omega
        have hb : b = 1 := by simp at hcl; omega
        have hc : c = 2 := by simp at hcl; omega
        subst ha hb hc; simp at h1
      · rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, hel, _⟩; simp at hel; omega
  rw [heq, Set.ncard_singleton]

lemma EF.AvB_ncard_of_Nset (hN : ∀ n, 4 ≤ n → (EF.Nset n).ncard = 2 ^ (n - 3)) :
    ∀ n, 1 ≤ n → (EF.AvB n).ncard = 2 ^ n - Nat.choose n 2 - 1 := by
  have hT : ∀ n, 3 ≤ n → (EF.Tset n).ncard = 2 ^ (n - 2) - 1 := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 2
      · subst hm; exact EF.Tset_three_ncard
      · rw [EF.Tset_step m (by omega), ih (by omega), hN (m + 1) (by omega)]
        have h1 : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
        have h2 : 2 ^ (m + 1 - 2) = 2 ^ (m - 2) + 2 ^ (m - 2) := by
          rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]; omega
        rw [show m + 1 - 3 = m - 2 by omega]; omega
  have hS : ∀ n, 2 ≤ n → (EF.Sset n).ncard = 2 ^ (n - 1) - n + 1 := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 1
      · subst hm; exact EF.Sset_two_ncard
      · rw [EF.Sset_step m (by omega), ih (by omega), hT (m + 1) (by omega)]
        have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
        have hmle : m ≤ 2 ^ (m - 1) := by
          clear ih hT hN
          have : ∀ k, 2 ≤ k → k ≤ 2 ^ (k - 1) := by
            intro k hk
            induction k with
            | zero => omega
            | succ j ihj =>
              by_cases hj : j = 1
              · subst hj; norm_num
              · have := ihj (by omega)
                rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]; omega
          exact this m (by omega)
        have h2 : 2 ^ (m + 1 - 1) = 2 ^ (m - 1) + 2 ^ (m - 1) := by
          rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]; omega
        rw [show m + 1 - 2 = m - 1 by omega]; omega
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; exact EF.AvB_one_ncard
    · rw [EF.AvB_step m (by omega), ih (by omega), hS (m + 1) (by omega)]
      have hchoose : Nat.choose (m + 1) 2 = Nat.choose m 2 + m := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; exact Nat.add_comm _ _
      have hle : Nat.choose m 2 + 1 ≤ 2 ^ m := by
        clear ih hS hT hN hchoose
        have : ∀ k, Nat.choose k 2 + 1 ≤ 2 ^ k := by
          intro k
          induction k with
          | zero => norm_num
          | succ j ihj =>
            have hc : Nat.choose (j + 1) 2 = Nat.choose j 2 + j := by
              rw [Nat.choose_succ_succ, Nat.choose_one_right]; exact Nat.add_comm _ _
            have hj : j ≤ 2 ^ j := Nat.le_of_lt Nat.lt_two_pow_self
            rw [hc, pow_succ]; omega
        exact this m
      have hm1 : m + 1 ≤ 2 ^ m := by
        clear ih hS hT hN hchoose hle
        have : ∀ k, 1 ≤ k → k + 1 ≤ 2 ^ k := by
          intro k hk
          induction k with
          | zero => omega
          | succ j ihj =>
            by_cases hj : j = 0
            · subst hj; norm_num
            · have := ihj (by omega); rw [pow_succ]; omega
        exact this m (by omega)
      rw [hchoose, pow_succ, show m + 1 - 1 = m by omega]; omega

def EF.rankIn (S : Finset ℕ) (i : ℕ) : ℕ :=
  (S.filter (· < i)).card

def EF.rankOut (a : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  ((Finset.Ico a i).filter (· ∉ S)).card

lemma EF.rankIn_lt_card {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    EF.rankIn S i < S.card := by
  unfold EF.rankIn
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨i, hi, by simp⟩

lemma EF.rankIn_strictMono {S : Finset ℕ} {i j : ℕ} (hi : i ∈ S) (_hj : j ∈ S) (hij : i < j) :
    EF.rankIn S i < EF.rankIn S j := by
  unfold EF.rankIn
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [hi, hij], by simp⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩

lemma EF.rankOut_lt_sub {a b : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Ico a b) {i : ℕ}
    (hia : a ≤ i) (hib : i < b) (hiS : i ∉ S) :
    EF.rankOut a S i < (b - a) - S.card := by
  unfold EF.rankOut
  have hsub : (Finset.Ico a i).filter (· ∉ S) ⊂ (Finset.Ico a b).filter (· ∉ S) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simp [hia, hib, hiS], by simp⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
      exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
  have hlt := Finset.card_lt_card hsub
  have hcard : ((Finset.Ico a b).filter (· ∉ S)).card = (b - a) - S.card := by
    rw [show (Finset.Ico a b).filter (· ∉ S) = Finset.Ico a b \ S by
      ext x; simp [Finset.mem_sdiff]]
    rw [Finset.card_sdiff_of_subset hS, Nat.card_Ico]
  omega

lemma EF.rankOut_strictMono {a : ℕ} {S : Finset ℕ} {i j : ℕ}
    (hia : a ≤ i) (hiS : i ∉ S) (_hjS : j ∉ S) (hij : i < j) :
    EF.rankOut a S i < EF.rankOut a S j := by
  unfold EF.rankOut
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [hia, hij, hiS], by simp⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩

lemma EF.perm_of_nodup_bounds (n : ℕ) (w : List ℕ) (hlen : w.length = n) (hnd : w.Nodup)
    (hbnd : ∀ i, i < n → 1 ≤ w.getD i 0 ∧ w.getD i 0 ≤ n) :
    w.Perm (List.range' 1 n) := by
  have hnd2 : (List.range' 1 n).Nodup := List.nodup_range'
  rw [List.perm_ext_iff_of_nodup hnd hnd2]
  have hsub : w.toFinset ⊆ (List.range' 1 n).toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have h1 := hbnd i (by omega)
    rw [EF.g_eq w i hi] at h1
    rw [EF.mem_range'_iff]; omega
  have hcard : w.toFinset.card = (List.range' 1 n).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hnd2, hlen, List.length_range']
  have heq : w.toFinset = (List.range' 1 n).toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  intro x
  rw [← List.mem_toFinset, ← List.mem_toFinset, heq]

lemma EF.strictly_inc_eq_rank {n a b : ℕ} {w : List ℕ} {S : Finset ℕ}
    (hS : ∀ i ∈ S, i < n)
    (himg : ∀ i ∈ S, a ≤ w.getD i 0 ∧ w.getD i 0 < b)
    (hsurj : ∀ x, a ≤ x → x < b → ∃ i ∈ S, w.getD i 0 = x)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, i < j → w.getD i 0 < w.getD j 0) :
    (S.card = b - a) ∧ ∀ i ∈ S, w.getD i 0 = a + EF.rankIn S i := by
  have hinj : ∀ i ∈ S, ∀ j ∈ S, w.getD i 0 = w.getD j 0 → i = j := by
    intro i hi j hj heq
    rcases lt_trichotomy i j with h | h | h
    · exact absurd heq (Nat.ne_of_lt (hmono i hi j hj h))
    · exact h
    · exact absurd heq.symm (Nat.ne_of_lt (hmono j hj i hi h))
  have himg_eq : S.image (fun i => w.getD i 0) = Finset.Ico a b := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact himg i hi
    · rintro ⟨h1, h2⟩; exact hsurj x h1 h2
  have hcard : S.card = b - a := by
    rw [← Nat.card_Ico a b, ← himg_eq]
    exact (Finset.card_image_of_injOn (fun i hi j hj h => hinj i hi j hj h)).symm
  refine ⟨hcard, ?_⟩
  intro i hi
  have hlt_eq : (S.filter (· < i)).image (fun j => w.getD j 0) = Finset.Ico a (w.getD i 0) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨j, ⟨hj, hji⟩, rfl⟩
      exact ⟨(himg j hj).1, hmono j hj i hi hji⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨j, hj, rfl⟩ := hsurj x h1 (lt_trans h2 (himg i hi).2)
      refine ⟨j, ⟨hj, ?_⟩, rfl⟩
      rcases lt_trichotomy j i with h | rfl | h
      · exact h
      · omega
      · have := hmono i hi j hj h; omega
  have hc2 : EF.rankIn S i = w.getD i 0 - a := by
    unfold EF.rankIn
    rw [← Nat.card_Ico a (w.getD i 0), ← hlt_eq]
    exact (Finset.card_image_of_injOn (fun j1 hj1 j2 hj2 h =>
      hinj j1 (Finset.mem_of_mem_filter _ hj1) j2 (Finset.mem_of_mem_filter _ hj2) h)).symm
  have := (himg i hi).1
  omega

lemma EF.Nset_facts {n : ℕ} (hn : 4 ≤ n) {w : List ℕ} (hw : w ∈ EF.Nset n) :
    w.getD 1 0 = 1 ∧ 2 ≤ w.getD 0 0 ∧ w.getD 0 0 < w.getD 2 0 ∧ 3 ≤ w.getD 2 0 := by
  have hf := EF.perm_facts n w hw.1.1.1.1.1
  have hw1 : w.getD 1 0 = 1 := by
    rcases EF.one_pos n w (by omega) hw.1.1.1.1.1 hw.1.1.1.1.2.1 hw.1.1.1.1.2.2 with h | h
    · exact absurd h hw.1.1.2
    · exact h
  have hk2 : 2 ≤ w.getD 0 0 := by
    have h1 := ((hf.2.2 _).mp (EF.g_mem w 0 (by omega))).1
    have hne := hw.1.1.2; omega
  have hm3 : 3 ≤ w.getD 2 0 := by
    have h1 := ((hf.2.2 _).mp (EF.g_mem w 2 (by omega))).1
    have hne1 : w.getD 2 0 ≠ 1 := by
      intro h; have := EF.g_inj w hf.2.1 2 1 (by omega) (by omega) (by omega); omega
    have hne2 := hw.2; omega
  have hkm : w.getD 0 0 < w.getD 2 0 := by
    by_contra hle; push Not at hle
    have hne : w.getD 0 0 ≠ w.getD 2 0 := by
      intro h; have := EF.g_inj w hf.2.1 0 2 (by omega) (by omega) h; omega
    have hgt : w.getD 2 0 < w.getD 0 0 := by omega
    have h2mem : (2 : ℕ) ∈ w := (hf.2.2 2).mpr ⟨by omega, by omega⟩
    set p2 := w.idxOf 2
    have hp2_lt : p2 < n := by rw [← hf.1]; exact EF.idx_lt w 2 h2mem
    have hp2_get : w.getD p2 0 = 2 := EF.idx_get w 2 h2mem
    have hp2_ge3 : 3 ≤ p2 := by
      by_contra hlt; push Not at hlt
      match p2 with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | _ + 3 => omega
    exact hw.1.1.1.1.2.2 ⟨0, 2, p2, by omega, by omega, by omega, by omega, by omega⟩
  exact ⟨hw1, hk2, hkm, hm3⟩

def EF.H1 (n : ℕ) : Set (List ℕ) :=
  {w | w ∈ EF.Nset n ∧ w.getD 2 0 = w.getD 0 0 + 1}

def EF.H2 (n : ℕ) : Set (List ℕ) :=
  {w | w ∈ EF.Nset n ∧ w.getD 2 0 ≠ w.getD 0 0 + 1}

def EF.valH1 (n : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  let s := S.card
  if i = 0 then s + 3
  else if i = 1 then 1
  else if i = 2 then s + 4
  else if i = n - 1 then s + 2
  else if i ∈ S then 2 + EF.rankIn S i
  else s + 5 + EF.rankOut 3 S i

def EF.formH1 (n : ℕ) (S : Finset ℕ) : List ℕ :=
  (List.range n).map (EF.valH1 n S)

lemma EF.formH1_length (n : ℕ) (S : Finset ℕ) : (EF.formH1 n S).length = n := by
  simp [EF.formH1]

lemma EF.formH1_getD (n : ℕ) (S : Finset ℕ) (i : ℕ) (hi : i < n) :
    (EF.formH1 n S).getD i 0 = EF.valH1 n S i := by
  simp [EF.formH1, List.getD_eq_getElem?_getD, hi]

lemma EF.formH1_mem_H1 {n : ℕ} (hn : 4 ≤ n) {S : Finset ℕ} (hS : S ⊆ Finset.Ico 3 (n - 1)) :
    EF.formH1 n S ∈ EF.H1 n := by
  set s := S.card
  have hs : s ≤ n - 4 := by
    have := Finset.card_le_card hS; rw [Nat.card_Ico] at this; omega
  have hU_inc : ∀ i j, i < j → j < n →
      (i = 0 ∨ i = 2 ∨ (3 ≤ i ∧ i < n - 1 ∧ i ∉ S)) →
      (j = 0 ∨ j = 2 ∨ (3 ≤ j ∧ j < n - 1 ∧ j ∉ S)) →
      EF.valH1 n S i < EF.valH1 n S j := by
    intro i j hij hjn hiU hjU
    unfold EF.valH1
    rcases hiU with rfl | rfl | ⟨hi3, hin, hiS⟩ <;> rcases hjU with rfl | rfl | ⟨hj3, hjn', hjS⟩
    · omega
    · simp
    · simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ n - 1 by omega, hjS, ↓reduceIte]; omega
    · omega
    · omega
    · simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ n - 1 by omega, hjS, ↓reduceIte]; omega
    · omega
    · omega
    · simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ n - 1 by omega, hiS,
        show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ n - 1 by omega, hjS, ↓reduceIte]
      have := EF.rankOut_strictMono hi3 hiS hjS hij; omega
  have hL_inc : ∀ i j, i < j → j < n →
      (i = 1 ∨ i ∈ S ∨ i = n - 1) →
      (j = 1 ∨ j ∈ S ∨ j = n - 1) →
      EF.valH1 n S i < EF.valH1 n S j := by
    intro i j hij hjn hiL hjL
    unfold EF.valH1
    rcases hiL with rfl | hiS | rfl <;> rcases hjL with rfl | hjS | rfl
    · omega
    · have hjI := Finset.mem_Ico.mp (hS hjS)
      simp only [Nat.one_ne_zero, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ n - 1 by omega, hjS, ↓reduceIte]; omega
    · simp only [Nat.one_ne_zero, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega,
        show n - 1 ≠ 2 by omega, ↓reduceIte]; omega
    · have hiI := Finset.mem_Ico.mp (hS hiS); omega
    · have hiI := Finset.mem_Ico.mp (hS hiS)
      have hjI := Finset.mem_Ico.mp (hS hjS)
      simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ n - 1 by omega, hiS,
        show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ n - 1 by omega, hjS, ↓reduceIte]
      have := EF.rankIn_strictMono hiS hjS hij; omega
    · have hiI := Finset.mem_Ico.mp (hS hiS)
      have hr := EF.rankIn_lt_card hiS
      simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ n - 1 by omega, hiS,
        show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, show n - 1 ≠ 2 by omega, ↓reduceIte]
      omega
    · omega
    · have hjI := Finset.mem_Ico.mp (hS hjS); omega
    · omega
  have hU_ge : ∀ i, i < n → (i = 0 ∨ i = 2 ∨ (3 ≤ i ∧ i < n - 1 ∧ i ∉ S)) →
      s + 3 ≤ EF.valH1 n S i := by
    intro i hin hiU
    unfold EF.valH1
    rcases hiU with rfl | rfl | ⟨hi3, hin', hiS⟩
    · simp [s]
    · simp [s]
    · simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ n - 1 by omega, hiS, ↓reduceIte]; omega
  have hL_lt : ∀ i, i < n → (i = 1 ∨ i ∈ S ∨ i = n - 1) →
      EF.valH1 n S i ≤ s + 2 := by
    intro i hin hiL
    unfold EF.valH1
    rcases hiL with rfl | hiS | rfl
    · simp
    · have hiI := Finset.mem_Ico.mp (hS hiS)
      have hr := EF.rankIn_lt_card hiS
      simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ n - 1 by omega, hiS, ↓reduceIte]; omega
    · simp only [show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, show n - 1 ≠ 2 by omega,
        ↓reduceIte]; omega
  have hpart : ∀ i, i < n →
      (i = 0 ∨ i = 2 ∨ (3 ≤ i ∧ i < n - 1 ∧ i ∉ S)) ∨ (i = 1 ∨ i ∈ S ∨ i = n - 1) := by
    intro i hin
    by_cases h0 : i = 0; · exact Or.inl (Or.inl h0)
    by_cases h1 : i = 1; · exact Or.inr (Or.inl h1)
    by_cases h2 : i = 2; · exact Or.inl (Or.inr (Or.inl h2))
    by_cases hn1 : i = n - 1; · exact Or.inr (Or.inr (Or.inr hn1))
    by_cases hiS : i ∈ S
    · exact Or.inr (Or.inr (Or.inl hiS))
    · exact Or.inl (Or.inr (Or.inr ⟨by omega, by omega, hiS⟩))
  have hinj : ∀ i j, i < n → j < n → EF.valH1 n S i = EF.valH1 n S j → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hij : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    rcases hpart i hi with hiU | hiL <;> rcases hpart j hj with hjU | hjL
    · exact absurd heq (Nat.ne_of_lt (hU_inc i j hij hj hiU hjU))
    · have := hU_ge i hi hiU; have := hL_lt j hj hjL; omega
    · have := hL_lt i hi hiL; have := hU_ge j hj hjU; omega
    · exact absurd heq (Nat.ne_of_lt (hL_inc i j hij hj hiL hjL))
  have hbnd : ∀ i, i < n → 1 ≤ (EF.formH1 n S).getD i 0 ∧ (EF.formH1 n S).getD i 0 ≤ n := by
    intro i hi
    rw [EF.formH1_getD n S i hi]
    unfold EF.valH1
    have hs' : S.card ≤ n - 4 := hs
    dsimp only
    split_ifs with c0 c1 c2 cn1 cS
    · omega
    · omega
    · omega
    · omega
    · have hr := EF.rankIn_lt_card cS; omega
    · have hr := EF.rankOut_lt_sub hS (by omega) (by omega) cS; omega
  have hnd : (EF.formH1 n S).Nodup := by
    unfold EF.formH1
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    simp only [List.mem_range] at hi hj
    exact hinj i j hi hj heq
  have hperm : (EF.formH1 n S).Perm (List.range' 1 n) :=
    EF.perm_of_nodup_bounds n _ (EF.formH1_length n S) hnd hbnd
  have hfish : EggeFishburnFiveLetter.isFishburn (EF.formH1 n S) := by
    intro i j hij hjl ⟨heq, hlt⟩
    rw [EF.formH1_length] at hjl
    rw [EF.formH1_getD n S i (by omega), EF.formH1_getD n S j (by omega)] at heq
    rw [EF.formH1_getD n S j (by omega), EF.formH1_getD n S (i + 1) (by omega)] at hlt
    rcases hpart i (by omega) with hiU | hiL <;> rcases hpart j (by omega) with hjU | hjL
    · have := hU_inc i j (by omega) hjl hiU hjU; omega
    · have h1 := hU_ge i (by omega) hiU
      have h2 := hL_lt j (by omega) hjL
      have hvi : EF.valH1 n S i = s + 3 := by omega
      have hi0 : i = 0 := hinj i 0 (by omega) (by omega) (by rw [hvi]; simp [EF.valH1, s])
      subst hi0
      simp only [EF.valH1, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte] at hlt
      omega
    · have := hL_lt i (by omega) hiL; have := hU_ge j (by omega) hjU; omega
    · have := hL_inc i j (by omega) hjl hiL hjL; omega
  have h321 : ¬ EF.Has321 (EF.formH1 n S) := by
    rintro ⟨a, b, c, hab, hbc, hcl, h1, h2⟩
    rw [EF.formH1_length] at hcl
    rw [EF.formH1_getD n S c (by omega), EF.formH1_getD n S b (by omega)] at h1
    rw [EF.formH1_getD n S b (by omega), EF.formH1_getD n S a (by omega)] at h2
    rcases hpart a (by omega) with ha | ha <;>
    rcases hpart b (by omega) with hb | hb <;>
    rcases hpart c (by omega) with hc | hc
    · have := hU_inc a b hab (by omega) ha hb; omega
    · have := hU_inc a b hab (by omega) ha hb; omega
    · have := hU_inc a c (by omega) (by omega) ha hc; omega
    · have := hL_inc b c hbc (by omega) hb hc; omega
    · have := hU_inc b c hbc (by omega) hb hc; omega
    · have := hL_inc a c (by omega) (by omega) ha hc; omega
    · have := hL_inc a b hab (by omega) ha hb; omega
    · have := hL_inc a b hab (by omega) ha hb; omega
  have h21354 : ¬ EF.Has21354 (EF.formH1 n S) := by
    rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, hel, h1, h2, h3, h4⟩
    rw [EF.formH1_length] at hel
    rw [EF.formH1_getD n S b (by omega), EF.formH1_getD n S a (by omega)] at h1
    rw [EF.formH1_getD n S a (by omega), EF.formH1_getD n S c (by omega)] at h2
    rw [EF.formH1_getD n S c (by omega), EF.formH1_getD n S e (by omega)] at h3
    rw [EF.formH1_getD n S e (by omega), EF.formH1_getD n S d (by omega)] at h4
    have haU : a = 0 ∨ a = 2 ∨ (3 ≤ a ∧ a < n - 1 ∧ a ∉ S) := by
      rcases hpart a (by omega) with h | haL
      · exact h
      · rcases hpart b (by omega) with hbU | hbL
        · have := hL_lt a (by omega) haL; have := hU_ge b (by omega) hbU; omega
        · have := hL_inc a b hab (by omega) haL hbL; omega
    have heL : e = 1 ∨ e ∈ S ∨ e = n - 1 := by
      rcases hpart e (by omega) with heU | h
      · rcases hpart d (by omega) with hdU | hdL
        · have := hU_inc d e hde (by omega) hdU heU; omega
        · have := hL_lt d (by omega) hdL; have := hU_ge e (by omega) heU; omega
      · exact h
    have := hU_ge a (by omega) haU
    have := hL_lt e (by omega) heL
    omega
  refine ⟨⟨⟨⟨⟨⟨hperm, hfish, h321⟩, h21354⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [EF.formH1_getD n S 0 (by omega)]; simp [EF.valH1]
  · rw [EF.formH1_getD n S (n - 1) (by omega)]
    simp [EF.valH1, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, show n - 1 ≠ 2 by omega]
    omega
  · rw [EF.formH1_getD n S 2 (by omega)]
    simp [EF.valH1, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
  · rw [EF.formH1_getD n S 2 (by omega), EF.formH1_getD n S 0 (by omega)]
    simp [EF.valH1, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]

lemma EF.H1_eq_formH1 {n : ℕ} (hn : 4 ≤ n) {w : List ℕ} (hw : w ∈ EF.H1 n) :
    w = EF.formH1 n ((Finset.Ico 3 (n - 1)).filter (fun i => w.getD i 0 < w.getD 0 0)) := by
  have hf := EF.perm_facts n w hw.1.1.1.1.1.1
  obtain ⟨hw1, hk2, hkm, hm3⟩ := EF.Nset_facts hn hw.1
  set k := w.getD 0 0
  have hw2 : w.getD 2 0 = k + 1 := hw.2
  have hk_le : k ≤ n - 1 := by
    have := ((hf.2.2 _).mp (EF.g_mem w 2 (by omega))).2; omega
  have hk3 : 3 ≤ k := by
    by_contra hlt; push Not at hlt
    have hk_eq : k = 2 := by omega
    have hn_mem : n ∈ w := (hf.2.2 n).mpr ⟨by omega, le_rfl⟩
    set pn := w.idxOf n
    have hpn_lt : pn < n := by rw [← hf.1]; exact EF.idx_lt w n hn_mem
    have hpn_get : w.getD pn 0 = n := EF.idx_get w n hn_mem
    have hpn_ne : pn ≠ n - 1 := by
      intro h; rw [h] at hpn_get; exact hw.1.1.2 hpn_get
    have hpn_ge3 : 3 ≤ pn := by
      by_contra h; push Not at h
      match pn with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | _ + 3 => omega
    have hlast_ge4 : 4 ≤ w.getD (n - 1) 0 := by
      have h1 := ((hf.2.2 _).mp (EF.g_mem w (n - 1) (by omega))).1
      have hne0 : w.getD (n - 1) 0 ≠ 2 := by
        intro h; have := EF.g_inj w hf.2.1 (n - 1) 0 (by omega) (by omega) (by omega); omega
      have hne1 : w.getD (n - 1) 0 ≠ 1 := by
        intro h; have := EF.g_inj w hf.2.1 (n - 1) 1 (by omega) (by omega) (by omega); omega
      have hne2 : w.getD (n - 1) 0 ≠ 3 := by
        intro h; have := EF.g_inj w hf.2.1 (n - 1) 2 (by omega) (by omega) (by omega); omega
      omega
    have hlast_lt : w.getD (n - 1) 0 < n := by
      have h1 := ((hf.2.2 _).mp (EF.g_mem w (n - 1) (by omega))).2
      have hne := hw.1.1.2; omega
    exact hw.1.1.1.1.2 ⟨0, 1, 2, pn, n - 1,
      by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  have hlast_lt_k : w.getD (n - 1) 0 < k := by
    by_contra hge; push Not at hge
    have hne0 : w.getD (n - 1) 0 ≠ k := by
      intro h; have := EF.g_inj w hf.2.1 (n - 1) 0 (by omega) (by omega) h; omega
    have hne2 : w.getD (n - 1) 0 ≠ k + 1 := by
      intro h; have := EF.g_inj w hf.2.1 (n - 1) 2 (by omega) (by omega) (by omega); omega
    have hlast_gt : k + 1 < w.getD (n - 1) 0 := by omega
    have hlast_lt_n : w.getD (n - 1) 0 < n := by
      have h1 := ((hf.2.2 _).mp (EF.g_mem w (n - 1) (by omega))).2
      have hne := hw.1.1.2; omega
    have hn_mem : n ∈ w := (hf.2.2 n).mpr ⟨by omega, le_rfl⟩
    set pn := w.idxOf n
    have hpn_lt : pn < n := by rw [← hf.1]; exact EF.idx_lt w n hn_mem
    have hpn_get : w.getD pn 0 = n := EF.idx_get w n hn_mem
    have hpn_ne : pn ≠ n - 1 := by intro h; rw [h] at hpn_get; exact hw.1.1.2 hpn_get
    have hpn_ge3 : 3 ≤ pn := by
      by_contra h; push Not at h
      match pn with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | _ + 3 => omega
    exact hw.1.1.1.1.2 ⟨0, 1, 2, pn, n - 1,
      by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  have hlow_inc : ∀ i j, 3 ≤ i → i < j → j < n →
      w.getD i 0 < k → w.getD j 0 < k → w.getD i 0 < w.getD j 0 := by
    intro i j hi3 hij hjn hwi hwj
    by_contra hle; push Not at hle
    have hne : w.getD i 0 ≠ w.getD j 0 := by
      intro h; have := EF.g_inj w hf.2.1 i j (by omega) (by omega) h; omega
    exact hw.1.1.1.1.1.2.2 ⟨0, i, j, by omega, by omega, by omega, by omega, by omega⟩
  have hlast_eq : w.getD (n - 1) 0 = k - 1 := by
    have hk1_mem : k - 1 ∈ w := (hf.2.2 (k - 1)).mpr ⟨by omega, by omega⟩
    set p := w.idxOf (k - 1)
    have hp_lt : p < n := by rw [← hf.1]; exact EF.idx_lt w (k - 1) hk1_mem
    have hp_get : w.getD p 0 = k - 1 := EF.idx_get w (k - 1) hk1_mem
    have hp_ge3 : 3 ≤ p := by
      by_contra h; push Not at h
      match p with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | _ + 3 => omega
    by_cases hpn : p = n - 1
    · rw [← hpn]; exact hp_get
    · have := hlow_inc p (n - 1) hp_ge3 (by omega) (by omega) (by omega) hlast_lt_k
      omega
  have hhi_inc : ∀ i j, 3 ≤ i → i < j → j < n - 1 →
      k + 2 ≤ w.getD i 0 → k + 2 ≤ w.getD j 0 → w.getD i 0 < w.getD j 0 := by
    intro i j hi3 hij hjn hwi hwj
    by_contra hle; push Not at hle
    have hne : w.getD i 0 ≠ w.getD j 0 := by
      intro h; have := EF.g_inj w hf.2.1 i j (by omega) (by omega) h; omega
    exact hw.1.1.1.1.2 ⟨0, 1, 2, i, j,
      by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  set S := (Finset.Ico 3 (n - 1)).filter (fun i => w.getD i 0 < k)
  have hS_spec := EF.strictly_inc_eq_rank (n := n) (a := 2) (b := k - 1) (w := w) (S := S)
    (fun i hi => by simp only [S, Finset.mem_filter, Finset.mem_Ico] at hi; omega)
    (fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hi
      have h1 := ((hf.2.2 _).mp (EF.g_mem w i (by omega))).1
      have hne1 : w.getD i 0 ≠ 1 := by
        intro h; have := EF.g_inj w hf.2.1 i 1 (by omega) (by omega) (by omega); omega
      have hnek1 : w.getD i 0 ≠ k - 1 := by
        intro h; have := EF.g_inj w hf.2.1 i (n - 1) (by omega) (by omega) (by omega); omega
      omega)
    (fun x hx1 hx2 => by
      have hx_mem : x ∈ w := (hf.2.2 x).mpr ⟨by omega, by omega⟩
      refine ⟨w.idxOf x, ?_, EF.idx_get w x hx_mem⟩
      have hlt : w.idxOf x < n := by rw [← hf.1]; exact EF.idx_lt w x hx_mem
      have hget : w.getD (w.idxOf x) 0 = x := EF.idx_get w x hx_mem
      simp only [S, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨?_, ?_⟩, by omega⟩
      · by_contra h; push Not at h
        interval_cases hpx : w.idxOf x <;> omega
      · by_contra h; push Not at h
        have heq : w.idxOf x = n - 1 := by omega
        rw [heq] at hget; omega)
    (fun i hi j hj hij => by
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hi hj
      exact hlow_inc i j hi.1.1 hij (by omega) hi.2 hj.2)
  set T := (Finset.Ico 3 (n - 1)).filter (· ∉ S)
  have hT_spec := EF.strictly_inc_eq_rank (n := n) (a := k + 2) (b := n + 1) (w := w) (S := T)
    (fun i hi => by simp only [T, Finset.mem_filter, Finset.mem_Ico] at hi; omega)
    (fun i hi => by
      simp only [T, S, Finset.mem_filter, Finset.mem_Ico] at hi
      have h2 := ((hf.2.2 _).mp (EF.g_mem w i (by omega))).2
      have hge : k ≤ w.getD i 0 := by
        by_contra hlt; push Not at hlt; exact hi.2 ⟨hi.1, hlt⟩
      have hne0 : w.getD i 0 ≠ k := by
        intro h; have := EF.g_inj w hf.2.1 i 0 (by omega) (by omega) h; omega
      have hne2 : w.getD i 0 ≠ k + 1 := by
        intro h; have := EF.g_inj w hf.2.1 i 2 (by omega) (by omega) (by omega); omega
      omega)
    (fun x hx1 hx2 => by
      have hx_mem : x ∈ w := (hf.2.2 x).mpr ⟨by omega, by omega⟩
      refine ⟨w.idxOf x, ?_, EF.idx_get w x hx_mem⟩
      have hlt : w.idxOf x < n := by rw [← hf.1]; exact EF.idx_lt w x hx_mem
      have hget : w.getD (w.idxOf x) 0 = x := EF.idx_get w x hx_mem
      simp only [T, S, Finset.mem_filter, Finset.mem_Ico]
      have hi3 : 3 ≤ w.idxOf x := by
        by_contra h; push Not at h
        interval_cases hpx : w.idxOf x <;> omega
      have hin1 : w.idxOf x < n - 1 := by
        by_contra h; push Not at h
        have heq : w.idxOf x = n - 1 := by omega
        rw [heq] at hget; omega
      exact ⟨⟨hi3, hin1⟩, fun h => by omega⟩)
    (fun i hi j hj hij => by
      simp only [T, S, Finset.mem_filter, Finset.mem_Ico] at hi hj
      have hwi : k + 2 ≤ w.getD i 0 := by
        have hge : k ≤ w.getD i 0 := by by_contra h; push Not at h; exact hi.2 ⟨hi.1, h⟩
        have hne0 : w.getD i 0 ≠ k := by intro h; have := EF.g_inj w hf.2.1 i 0 (by omega) (by omega) h; omega
        have hne2 : w.getD i 0 ≠ k + 1 := by intro h; have := EF.g_inj w hf.2.1 i 2 (by omega) (by omega) (by omega); omega
        omega
      have hwj : k + 2 ≤ w.getD j 0 := by
        have hge : k ≤ w.getD j 0 := by by_contra h; push Not at h; exact hj.2 ⟨hj.1, h⟩
        have hne0 : w.getD j 0 ≠ k := by intro h; have := EF.g_inj w hf.2.1 j 0 (by omega) (by omega) h; omega
        have hne2 : w.getD j 0 ≠ k + 1 := by intro h; have := EF.g_inj w hf.2.1 j 2 (by omega) (by omega) (by omega); omega
        omega
      exact hhi_inc i j hi.1.1 hij hj.1.2 hwi hwj)
  apply List.ext_getElem (by rw [hf.1, EF.formH1_length])
  intro i hi1 hi2
  rw [← EF.g_eq w i hi1, ← EF.g_eq (EF.formH1 n S) i hi2, EF.formH1_getD n S i (by omega)]
  unfold EF.valH1
  have hS_card : S.card + 3 = k := by omega
  dsimp only
  split_ifs with c0 c1 c2 cn1 cS
  · subst c0; omega
  · subst c1; exact hw1
  · subst c2; omega
  · subst cn1; omega
  · exact hS_spec.2 i cS
  · have hiT : i ∈ T := by simp [T, cS]; omega
    have hval := hT_spec.2 i hiT
    have hrk : EF.rankIn T i = EF.rankOut 3 S i := by
      unfold EF.rankIn EF.rankOut
      congr 1; ext x
      simp only [T, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩
    omega

lemma EF.H1_ncard (n : ℕ) (hn : 4 ≤ n) : (EF.H1 n).ncard = 2 ^ (n - 4) := by
  set P := (Finset.Ico 3 (n - 1)).powerset
  have hP_card : P.card = 2 ^ (n - 4) := by
    rw [Finset.card_powerset, Nat.card_Ico]; rw [show n - 1 - 3 = n - 4 by omega]
  rw [← hP_card, ← Set.ncard_coe_finset]
  symm
  refine EF.ncard_bij (P : Set (Finset ℕ)) (EF.H1 n) P.finite_toSet
    (EF.formH1 n) (fun w => (Finset.Ico 3 (n - 1)).filter (fun i => w.getD i 0 < w.getD 0 0))
    ?_ ?_ ?_ ?_
  · intro S hS
    simp only [P, Finset.mem_coe, Finset.mem_powerset] at hS
    exact EF.formH1_mem_H1 hn hS
  · intro w _
    simp only [P, Finset.mem_coe, Finset.mem_powerset]
    exact Finset.filter_subset _ _
  · intro S hS
    simp only [P, Finset.mem_coe, Finset.mem_powerset] at hS
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hlt⟩
      rw [EF.formH1_getD n S i (by omega), EF.formH1_getD n S 0 (by omega)] at hlt
      unfold EF.valH1 at hlt
      simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ n - 1 by omega, ↓reduceIte] at hlt
      by_contra hni; simp only [hni, ↓reduceIte] at hlt; omega
    · intro hiS
      have hiI := Finset.mem_Ico.mp (hS hiS)
      refine ⟨hiI, ?_⟩
      rw [EF.formH1_getD n S i (by omega), EF.formH1_getD n S 0 (by omega)]
      unfold EF.valH1
      simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ n - 1 by omega, hiS, ↓reduceIte]
      have := EF.rankIn_lt_card hiS; omega
  · intro w hw
    exact (EF.H1_eq_formH1 hn hw).symm

def EF.valH2None (n : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 2
  else if i = 1 then 1
  else if i = 2 then n
  else i

def EF.formH2None (n : ℕ) : List ℕ :=
  (List.range n).map (EF.valH2None n)

def EF.valH2Some (n r : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  let s := S.card
  let k := s + 3
  let m := k + r + 1
  if i = 0 then k
  else if i = 1 then 1
  else if i = 2 then m
  else if i = 3 then 2
  else if i < n - r then
    if i ∈ S then 3 + EF.rankIn S i
    else m + 1 + EF.rankOut 4 S i
  else k + 1 + (i - (n - r))

def EF.formH2Some (n r : ℕ) (S : Finset ℕ) : List ℕ :=
  (List.range n).map (EF.valH2Some n r S)

def EF.formH2 (n : ℕ) : Option (ℕ × Finset ℕ) → List ℕ
  | none => EF.formH2None n
  | some (r, S) => EF.formH2Some n r S

lemma EF.formH2None_mem_H2 {n : ℕ} (hn : 4 ≤ n) : EF.formH2None n ∈ EF.H2 n := by
  have hlen : (EF.formH2None n).length = n := by simp [EF.formH2None]
  have hget : ∀ i, i < n → (EF.formH2None n).getD i 0 = EF.valH2None n i := by
    intro i hi; simp [EF.formH2None, List.getD_eq_getElem?_getD, hi]
  have hnd : (EF.formH2None n).Nodup := by
    unfold EF.formH2None
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    simp only [List.mem_range] at hi hj
    unfold EF.valH2None at heq
    split_ifs at heq <;> omega
  have hbnd : ∀ i, i < n → 1 ≤ (EF.formH2None n).getD i 0 ∧ (EF.formH2None n).getD i 0 ≤ n := by
    intro i hi; rw [hget i hi]; unfold EF.valH2None; split_ifs <;> omega
  have hperm : (EF.formH2None n).Perm (List.range' 1 n) :=
    EF.perm_of_nodup_bounds n _ hlen hnd hbnd
  have hfish : EggeFishburnFiveLetter.isFishburn (EF.formH2None n) := by
    intro i j hij hjl ⟨heq, hlt⟩
    rw [hlen] at hjl
    rw [hget i (by omega), hget j (by omega)] at heq
    rw [hget j (by omega), hget (i + 1) (by omega)] at hlt
    unfold EF.valH2None at heq hlt
    split_ifs at heq hlt <;> omega
  have h321 : ¬ EF.Has321 (EF.formH2None n) := by
    rintro ⟨a, b, c, hab, hbc, hcl, h1, h2⟩
    rw [hlen] at hcl
    rw [hget c (by omega), hget b (by omega)] at h1
    rw [hget b (by omega), hget a (by omega)] at h2
    unfold EF.valH2None at h1 h2
    split_ifs at h1 h2 <;> omega
  have h21354 : ¬ EF.Has21354 (EF.formH2None n) := by
    rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, hel, h1, h2, h3, h4⟩
    rw [hlen] at hel
    rw [hget e (by omega), hget d (by omega)] at h4
    unfold EF.valH2None at h4
    have hd3 : 3 ≤ d := by omega
    have he3 : 3 ≤ e := by omega
    simp only [show d ≠ 0 by omega, show d ≠ 1 by omega, show d ≠ 2 by omega,
      show e ≠ 0 by omega, show e ≠ 1 by omega, show e ≠ 2 by omega, ↓reduceIte] at h4
    omega
  refine ⟨⟨⟨⟨⟨⟨hperm, hfish, h321⟩, h21354⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hget 0 (by omega)]; simp [EF.valH2None]
  · rw [hget (n - 1) (by omega)]
    simp [EF.valH2None, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, show n - 1 ≠ 2 by omega]
    omega
  · rw [hget 2 (by omega)]
    simp [EF.valH2None, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]; omega
  · rw [hget 2 (by omega), hget 0 (by omega)]
    simp [EF.valH2None, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]; omega

lemma EF.formH2Some_mem_H2 {n r : ℕ} (hn : 4 ≤ n) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 4)
    {S : Finset ℕ} (hS : S ⊆ Finset.Ico 4 (n - r)) :
    EF.formH2Some n r S ∈ EF.H2 n := by
  set s := S.card
  set k := s + 3
  set m := k + r + 1
  have hs : s ≤ n - r - 4 := by
    have := Finset.card_le_card hS; rw [Nat.card_Ico] at this; omega
  have hlen : (EF.formH2Some n r S).length = n := by simp [EF.formH2Some]
  have hget : ∀ i, i < n → (EF.formH2Some n r S).getD i 0 = EF.valH2Some n r S i := by
    intro i hi; simp [EF.formH2Some, List.getD_eq_getElem?_getD, hi]
  have hU_inc : ∀ i j, i < j → j < n →
      (i = 0 ∨ i = 2 ∨ (4 ≤ i ∧ i < n - r ∧ i ∉ S)) →
      (j = 0 ∨ j = 2 ∨ (4 ≤ j ∧ j < n - r ∧ j ∉ S)) →
      EF.valH2Some n r S i < EF.valH2Some n r S j := by
    intro i j hij hjn hiU hjU
    unfold EF.valH2Some
    rcases hiU with rfl | rfl | ⟨hi4, hir, hiS⟩ <;> rcases hjU with rfl | rfl | ⟨hj4, hjr, hjS⟩
    · omega
    · simp
    · simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, hjr, hjS, ↓reduceIte]; omega
    · omega
    · omega
    · simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, hjr, hjS, ↓reduceIte]; omega
    · omega
    · omega
    · simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ 3 by omega, hir, hiS,
        show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, hjr, hjS, ↓reduceIte]
      have := EF.rankOut_strictMono hi4 hiS hjS hij; omega
  have hL_inc : ∀ i j, i < j → j < n →
      (i = 1 ∨ i = 3 ∨ i ∈ S ∨ n - r ≤ i) →
      (j = 1 ∨ j = 3 ∨ j ∈ S ∨ n - r ≤ j) →
      EF.valH2Some n r S i < EF.valH2Some n r S j := by
    intro i j hij hjn hiL hjL
    unfold EF.valH2Some
    rcases hiL with rfl | rfl | hiS | hir <;> rcases hjL with rfl | rfl | hjS | hjr
    · omega
    · simp
    · have hjI := Finset.mem_Ico.mp (hS hjS)
      simp only [Nat.one_ne_zero, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, hjI.2, hjS, ↓reduceIte]; omega
    · simp only [Nat.one_ne_zero, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, show ¬(j < n - r) by omega, ↓reduceIte]; omega
    · omega
    · omega
    · have hjI := Finset.mem_Ico.mp (hS hjS)
      simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
        show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, hjI.2, hjS, ↓reduceIte]; omega
    · simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
        show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, show ¬(j < n - r) by omega, ↓reduceIte]; omega
    · have hiI := Finset.mem_Ico.mp (hS hiS); omega
    · have hiI := Finset.mem_Ico.mp (hS hiS); omega
    · have hiI := Finset.mem_Ico.mp (hS hiS)
      have hjI := Finset.mem_Ico.mp (hS hjS)
      simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ 3 by omega, hiI.2, hiS,
        show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, hjI.2, hjS, ↓reduceIte]
      have := EF.rankIn_strictMono hiS hjS hij; omega
    · have hiI := Finset.mem_Ico.mp (hS hiS)
      have hr := EF.rankIn_lt_card hiS
      simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ 3 by omega, hiI.2, hiS,
        show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, show ¬(j < n - r) by omega, ↓reduceIte]; omega
    · omega
    · omega
    · have hjI := Finset.mem_Ico.mp (hS hjS); omega
    · simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ 3 by omega, show ¬(i < n - r) by omega,
        show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, show ¬(j < n - r) by omega, ↓reduceIte]; omega
  have hpart : ∀ i, i < n →
      (i = 0 ∨ i = 2 ∨ (4 ≤ i ∧ i < n - r ∧ i ∉ S)) ∨
      (i = 1 ∨ i = 3 ∨ i ∈ S ∨ n - r ≤ i) := by
    intro i hin
    by_cases h0 : i = 0; · exact Or.inl (Or.inl h0)
    by_cases h1 : i = 1; · exact Or.inr (Or.inl h1)
    by_cases h2 : i = 2; · exact Or.inl (Or.inr (Or.inl h2))
    by_cases h3 : i = 3; · exact Or.inr (Or.inr (Or.inl h3))
    by_cases hir : i < n - r
    · by_cases hiS : i ∈ S
      · exact Or.inr (Or.inr (Or.inr (Or.inl hiS)))
      · exact Or.inl (Or.inr (Or.inr ⟨by omega, hir, hiS⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  have hL_le : ∀ i, i < n → (i = 1 ∨ i = 3 ∨ i ∈ S ∨ n - r ≤ i) →
      EF.valH2Some n r S i ≤ m - 1 := by
    intro i hin hiL
    unfold EF.valH2Some
    rcases hiL with rfl | rfl | hiS | hir
    · simp; omega
    · simp; omega
    · have hiI := Finset.mem_Ico.mp (hS hiS)
      have hr := EF.rankIn_lt_card hiS
      simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ 3 by omega, hiI.2, hiS, ↓reduceIte]; omega
    · simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ 3 by omega, show ¬(i < n - r) by omega, ↓reduceIte]; omega
  have hL_ne_k : ∀ i, i < n → (i = 1 ∨ i = 3 ∨ i ∈ S ∨ n - r ≤ i) →
      EF.valH2Some n r S i ≠ k := by
    intro i hin hiL
    unfold EF.valH2Some
    rcases hiL with rfl | rfl | hiS | hir
    · simp; omega
    · simp; omega
    · have hiI := Finset.mem_Ico.mp (hS hiS)
      have hr := EF.rankIn_lt_card hiS
      simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ 3 by omega, hiI.2, hiS, ↓reduceIte]; omega
    · simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ 3 by omega, show ¬(i < n - r) by omega, ↓reduceIte]; omega
  have hU_ge_m : ∀ i, i < n → (i = 2 ∨ (4 ≤ i ∧ i < n - r ∧ i ∉ S)) →
      m ≤ EF.valH2Some n r S i := by
    intro i hin hiU
    unfold EF.valH2Some
    rcases hiU with rfl | ⟨hi4, hir, hiS⟩
    · simp; omega
    · simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ 3 by omega, hir, hiS, ↓reduceIte]; omega
  have hinj : ∀ i j, i < n → j < n → EF.valH2Some n r S i = EF.valH2Some n r S j → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hij : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    rcases hpart i hi with hiU | hiL <;> rcases hpart j hj with hjU | hjL
    · exact absurd heq (Nat.ne_of_lt (hU_inc i j hij hj hiU hjU))
    · rcases hiU with rfl | hiU2
      · exact hL_ne_k j hj hjL (by rw [← heq]; simp [EF.valH2Some, k, s])
      · have := hU_ge_m i hi hiU2; have := hL_le j hj hjL; omega
    · rcases hjU with rfl | hjU2
      · omega
      · have := hU_ge_m j hj hjU2; have := hL_le i hi hiL; omega
    · exact absurd heq (Nat.ne_of_lt (hL_inc i j hij hj hiL hjL))
  have hbnd : ∀ i, i < n → 1 ≤ (EF.formH2Some n r S).getD i 0 ∧ (EF.formH2Some n r S).getD i 0 ≤ n := by
    intro i hi
    rw [hget i hi]
    unfold EF.valH2Some
    have hs' : S.card ≤ n - r - 4 := hs
    dsimp only
    split_ifs with c0 c1 c2 c3 cr cS
    · omega
    · omega
    · omega
    · omega
    · have := EF.rankIn_lt_card cS; omega
    · have := EF.rankOut_lt_sub hS (by omega) cr cS; omega
    · omega
  have hnd : (EF.formH2Some n r S).Nodup := by
    unfold EF.formH2Some
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    simp only [List.mem_range] at hi hj
    exact hinj i j hi hj heq
  have hperm : (EF.formH2Some n r S).Perm (List.range' 1 n) :=
    EF.perm_of_nodup_bounds n _ hlen hnd hbnd
  have hfish : EggeFishburnFiveLetter.isFishburn (EF.formH2Some n r S) := by
    intro i j hij hjl ⟨heq, hlt⟩
    rw [hlen] at hjl
    rw [hget i (by omega), hget j (by omega)] at heq
    rw [hget j (by omega), hget (i + 1) (by omega)] at hlt
    rcases hpart i (by omega) with hiU | hiL <;> rcases hpart j (by omega) with hjU | hjL
    · have := hU_inc i j (by omega) hjl hiU hjU; omega
    · rcases hiU with rfl | rfl | ⟨hi4, hir, hiS⟩
      · simp only [EF.valH2Some, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte] at hlt; omega
      · have hv3 : EF.valH2Some n r S (2 + 1) = 2 := by simp [EF.valH2Some]
        rw [hv3] at hlt
        have h1 := (hbnd j (by omega)).1; rw [hget j (by omega)] at h1; omega
      · have hvi : m + 1 ≤ EF.valH2Some n r S i := by
          unfold EF.valH2Some; dsimp only
          simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
            show i ≠ 3 by omega, hir, hiS, ↓reduceIte]; change S.card + 3 + r + 1 + 1 ≤ _; omega
        have hvj := hL_le j (by omega) hjL
        omega
    · rcases hjU with rfl | rfl | ⟨hj4, hjr, hjS⟩
      · omega
      · rcases hiL with rfl | rfl | hiS | hir
        · omega
        · omega
        · have := (Finset.mem_Ico.mp (hS hiS)).1; omega
        · omega
      · have hvj := hU_ge_m j (by omega) (Or.inr ⟨hj4, hjr, hjS⟩)
        have hvi := hL_le i (by omega) hiL
        omega
    · have := hL_inc i j (by omega) hjl hiL hjL; omega
  have h321 : ¬ EF.Has321 (EF.formH2Some n r S) := by
    rintro ⟨a, b, c, hab, hbc, hcl, h1, h2⟩
    rw [hlen] at hcl
    rw [hget c (by omega), hget b (by omega)] at h1
    rw [hget b (by omega), hget a (by omega)] at h2
    rcases hpart a (by omega) with ha | ha <;>
    rcases hpart b (by omega) with hb | hb <;>
    rcases hpart c (by omega) with hc | hc
    · have := hU_inc a b hab (by omega) ha hb; omega
    · have := hU_inc a b hab (by omega) ha hb; omega
    · have := hU_inc a c (by omega) (by omega) ha hc; omega
    · have := hL_inc b c hbc (by omega) hb hc; omega
    · have := hU_inc b c hbc (by omega) hb hc; omega
    · have := hL_inc a c (by omega) (by omega) ha hc; omega
    · have := hL_inc a b hab (by omega) ha hb; omega
    · have := hL_inc a b hab (by omega) ha hb; omega
  have h21354 : ¬ EF.Has21354 (EF.formH2Some n r S) := by
    rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, hel, h1, h2, h3, h4⟩
    rw [hlen] at hel
    rw [hget b (by omega), hget a (by omega)] at h1
    rw [hget a (by omega), hget c (by omega)] at h2
    rw [hget c (by omega), hget e (by omega)] at h3
    rw [hget e (by omega), hget d (by omega)] at h4
    have haU : a = 0 ∨ a = 2 ∨ (4 ≤ a ∧ a < n - r ∧ a ∉ S) := by
      rcases hpart a (by omega) with h | haL
      · exact h
      · rcases hpart b (by omega) with hbU | hbL
        · rcases hbU with rfl | hbU2
          · omega
          · have := hL_le a (by omega) haL; have := hU_ge_m b (by omega) hbU2; omega
        · have := hL_inc a b hab (by omega) haL hbL; omega
    have hdU : d = 0 ∨ d = 2 ∨ (4 ≤ d ∧ d < n - r ∧ d ∉ S) := by
      rcases hpart d (by omega) with h | hdL
      · exact h
      · rcases hpart e (by omega) with heU | heL
        · rcases heU with rfl | heU2
          · omega
          · have := hL_le d (by omega) hdL; have := hU_ge_m e (by omega) heU2; omega
        · have := hL_inc d e hde (by omega) hdL heL; omega
    have heL : e = 1 ∨ e = 3 ∨ e ∈ S ∨ n - r ≤ e := by
      rcases hpart e (by omega) with heU | h
      · have := hU_inc d e hde (by omega) hdU heU; omega
      · exact h
    have hve_le := hL_le e (by omega) heL
    have ha0 : a = 0 := by
      rcases haU with rfl | haU2
      · rfl
      · have := hU_ge_m a (by omega) haU2; omega
    subst ha0
    have hva : EF.valH2Some n r S 0 = k := by simp [EF.valH2Some, k, s]
    have hvc_gt : k < EF.valH2Some n r S c := by omega
    have hvc_lt : EF.valH2Some n r S c < m := by omega
    have hc_ge : n - r ≤ c := by
      rcases hpart c (by omega) with hcU | hcL
      · rcases hcU with rfl | hcU2
        · omega
        · have := hU_ge_m c (by omega) hcU2; omega
      · rcases hcL with rfl | rfl | hcS | hcr
        · simp [EF.valH2Some, k] at hvc_gt
        · simp [EF.valH2Some, k] at hvc_gt
        · have hcI := Finset.mem_Ico.mp (hS hcS)
          have hr := EF.rankIn_lt_card hcS
          unfold EF.valH2Some at hvc_gt; dsimp only at hvc_gt
          simp only [show c ≠ 0 by omega, show c ≠ 1 by omega, show c ≠ 2 by omega,
            show c ≠ 3 by omega, hcI.2, hcS, ↓reduceIte] at hvc_gt
          have : k = S.card + 3 := rfl; omega
        · exact hcr
    rcases hdU with rfl | rfl | ⟨_, hdr, _⟩ <;> omega
  refine ⟨⟨⟨⟨⟨⟨hperm, hfish, h321⟩, h21354⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hget 0 (by omega)]; simp [EF.valH2Some]
  · rw [hget (n - 1) (by omega)]
    simp only [EF.valH2Some, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega,
      show n - 1 ≠ 2 by omega, show n - 1 ≠ 3 by omega, show ¬(n - 1 < n - r) by omega, ↓reduceIte]
    have hs' : S.card ≤ n - r - 4 := hs; omega
  · rw [hget 2 (by omega)]
    simp [EF.valH2Some, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]; omega
  · rw [hget 2 (by omega), hget 0 (by omega)]
    simp [EF.valH2Some, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]; omega

lemma EF.H2_classify {n : ℕ} (hn : 4 ≤ n) {w : List ℕ} (hw : w ∈ EF.H2 n) :
    (w.getD 0 0 = 2 ∧ w = EF.formH2None n) ∨
    (3 ≤ w.getD 0 0 ∧
      let k := w.getD 0 0
      let r := w.getD 2 0 - k - 1
      let S := (Finset.Ico 4 (n - r)).filter (fun i => w.getD i 0 < k)
      1 ≤ r ∧ r ≤ n - 4 ∧ w = EF.formH2Some n r S) := by
  have hf := EF.perm_facts n w hw.1.1.1.1.1.1
  obtain ⟨hw1, hk2, hkm, hm3⟩ := EF.Nset_facts hn hw.1
  set k := w.getD 0 0
  set m := w.getD 2 0
  have hkm2 : k + 2 ≤ m := by have := hw.2; omega
  have hm_le : m ≤ n := ((hf.2.2 _).mp (EF.g_mem w 2 (by omega))).2
  by_cases hk_two : k = 2
  · left
    refine ⟨hk_two, ?_⟩
    have hm_eq : m = n := by
      by_contra hne
      have hmlt : m < n := by omega
      have hn_mem : n ∈ w := (hf.2.2 n).mpr ⟨by omega, le_rfl⟩
      set pn := w.idxOf n
      have hpn_lt : pn < n := by rw [← hf.1]; exact EF.idx_lt w n hn_mem
      have hpn_get : w.getD pn 0 = n := EF.idx_get w n hn_mem
      have hpn_ne : pn ≠ n - 1 := by intro h; rw [h] at hpn_get; exact hw.1.1.2 hpn_get
      have hpn_ge3 : 3 ≤ pn := by
        by_contra h; push Not at h
        match pn with
        | 0 => omega
        | 1 => omega
        | 2 => omega
        | _ + 3 => omega
      have hw3_lt_m : w.getD 3 0 < m := by
        by_contra hge; push Not at hge
        have hne3 : w.getD 3 0 ≠ m := by
          intro h; have := EF.g_inj w hf.2.1 3 2 (by omega) (by omega) h; omega
        have hm1_mem : m - 1 ∈ w := (hf.2.2 (m - 1)).mpr ⟨by omega, by omega⟩
        set p := w.idxOf (m - 1)
        have hp_lt : p < n := by rw [← hf.1]; exact EF.idx_lt w (m - 1) hm1_mem
        have hp_get : w.getD p 0 = m - 1 := EF.idx_get w (m - 1) hm1_mem
        have hp_ge4 : 4 ≤ p := by
          by_contra h; push Not at h
          match p with
          | 0 => omega
          | 1 => omega
          | 2 => omega
          | 3 => omega
          | _ + 4 => omega
        exact hw.1.1.1.1.1.2.1 2 p (by omega) (by rw [hf.1]; omega) ⟨by omega, by change w.getD p 0 + 1 < w.getD 3 0; omega⟩
      have hw3_ge3 : 3 ≤ w.getD 3 0 := by
        have h1 := ((hf.2.2 _).mp (EF.g_mem w 3 (by omega))).1
        have hne0 : w.getD 3 0 ≠ 2 := by
          intro h; have := EF.g_inj w hf.2.1 3 0 (by omega) (by omega) (by omega); omega
        have hne1 : w.getD 3 0 ≠ 1 := by
          intro h; have := EF.g_inj w hf.2.1 3 1 (by omega) (by omega) (by omega); omega
        omega
      have hpn_ge4 : 4 ≤ pn := by
        by_contra h; push Not at h
        have : pn = 3 := by omega
        rw [this] at hpn_get; omega
      have hlast_lt_n : w.getD (n - 1) 0 < n := by
        have h1 := ((hf.2.2 _).mp (EF.g_mem w (n - 1) (by omega))).2
        have hne := hw.1.1.2; omega
      have hlast_ne3 : w.getD (n - 1) 0 ≠ w.getD 3 0 := by
        intro h; have := EF.g_inj w hf.2.1 (n - 1) 3 (by omega) (by omega) h; omega
      rcases lt_or_gt_of_ne hlast_ne3 with hlt | hgt
      · exact hw.1.1.1.1.1.2.2 ⟨2, 3, n - 1, by omega, by omega, by omega, by omega, by omega⟩
      · exact hw.1.1.1.1.2 ⟨0, 1, 3, pn, n - 1,
          by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega⟩
    have hinc3 : ∀ i j, 3 ≤ i → i < j → j < n → w.getD i 0 < w.getD j 0 := by
      intro i j hi3 hij hjn
      by_contra hle; push Not at hle
      have hne : w.getD i 0 ≠ w.getD j 0 := by
        intro h; have := EF.g_inj w hf.2.1 i j (by omega) (by omega) h; omega
      have hwi_lt : w.getD i 0 < n := by
        have h1 := ((hf.2.2 _).mp (EF.g_mem w i (by omega))).2
        have hne2 : w.getD i 0 ≠ n := by
          intro h; have := EF.g_inj w hf.2.1 i 2 (by omega) (by omega) (by omega); omega
        omega
      exact hw.1.1.1.1.1.2.2 ⟨2, i, j, by omega, by omega, by omega, by omega, by omega⟩
    have hspec := EF.strictly_inc_eq_rank (n := n) (a := 3) (b := n) (w := w) (S := Finset.Ico 3 n)
      (fun i hi => by simp only [Finset.mem_Ico] at hi; omega)
      (fun i hi => by
        simp only [Finset.mem_Ico] at hi
        have h1 := (hf.2.2 _).mp (EF.g_mem w i (by omega))
        have hne0 : w.getD i 0 ≠ 2 := by
          intro h; have := EF.g_inj w hf.2.1 i 0 (by omega) (by omega) (by omega); omega
        have hne1 : w.getD i 0 ≠ 1 := by
          intro h; have := EF.g_inj w hf.2.1 i 1 (by omega) (by omega) (by omega); omega
        have hne2 : w.getD i 0 ≠ n := by
          intro h; have := EF.g_inj w hf.2.1 i 2 (by omega) (by omega) (by omega); omega
        omega)
      (fun x hx1 hx2 => by
        have hx_mem : x ∈ w := (hf.2.2 x).mpr ⟨by omega, by omega⟩
        refine ⟨w.idxOf x, ?_, EF.idx_get w x hx_mem⟩
        have hlt : w.idxOf x < n := by rw [← hf.1]; exact EF.idx_lt w x hx_mem
        have hget : w.getD (w.idxOf x) 0 = x := EF.idx_get w x hx_mem
        simp only [Finset.mem_Ico]
        refine ⟨?_, hlt⟩
        by_contra h; push Not at h
        interval_cases hpx : w.idxOf x <;> omega)
      (fun i hi j hj hij => by
        simp only [Finset.mem_Ico] at hi hj
        exact hinc3 i j hi.1 hij hj.2)
    apply List.ext_getElem (by rw [hf.1]; simp [EF.formH2None])
    intro i hi1 hi2
    rw [← EF.g_eq w i hi1, ← EF.g_eq (EF.formH2None n) i hi2]
    have hget : (EF.formH2None n).getD i 0 = EF.valH2None n i := by
      simp [EF.formH2None, List.getD_eq_getElem?_getD, show i < n by omega]
    rw [hget]; unfold EF.valH2None
    split_ifs with c0 c1 c2
    · subst c0; exact hk_two
    · subst c1; exact hw1
    · subst c2; exact hm_eq
    · have hiI : i ∈ Finset.Ico 3 n := by simp; omega
      have hv := hspec.2 i hiI
      have hrk : EF.rankIn (Finset.Ico 3 n) i = i - 3 := by
        unfold EF.rankIn
        rw [show (Finset.Ico 3 n).filter (· < i) = Finset.Ico 3 i by
          ext x; simp only [Finset.mem_filter, Finset.mem_Ico]; omega]
        rw [Nat.card_Ico]
      omega
  · right
    have hk3 : 3 ≤ k := by omega
    have hw3 : w.getD 3 0 = 2 := by
      have h2_mem : (2 : ℕ) ∈ w := (hf.2.2 2).mpr ⟨by omega, by omega⟩
      set p2 := w.idxOf 2
      have hp2_lt : p2 < n := by rw [← hf.1]; exact EF.idx_lt w 2 h2_mem
      have hp2_get : w.getD p2 0 = 2 := EF.idx_get w 2 h2_mem
      have hp2_ge3 : 3 ≤ p2 := by
        by_contra h; push Not at h
        match p2 with
        | 0 => omega
        | 1 => omega
        | 2 => omega
        | _ + 3 => omega
      by_cases hp2_eq : p2 = 3
      · rw [← hp2_eq]; exact hp2_get
      · exfalso
        have hne3 : w.getD 3 0 ≠ m := by
          intro h; have := EF.g_inj w hf.2.1 3 2 (by omega) (by omega) h; omega
        have hw3_gt2 : 2 < w.getD 3 0 := by
          have h1 := ((hf.2.2 _).mp (EF.g_mem w 3 (by omega))).1
          have hne1 : w.getD 3 0 ≠ 1 := by
            intro h; have := EF.g_inj w hf.2.1 3 1 (by omega) (by omega) (by omega); omega
          have hne2 : w.getD 3 0 ≠ 2 := by
            intro h; have := EF.g_inj w hf.2.1 3 p2 (by omega) (by omega) (by omega); omega
          omega
        rcases lt_or_gt_of_ne hne3 with hlt | hgt
        · exact hw.1.1.1.1.1.2.2 ⟨2, 3, p2, by omega, by omega, by omega, by omega, by omega⟩
        · have hm1_mem : m - 1 ∈ w := (hf.2.2 (m - 1)).mpr ⟨by omega, by omega⟩
          set p := w.idxOf (m - 1)
          have hp_lt : p < n := by rw [← hf.1]; exact EF.idx_lt w (m - 1) hm1_mem
          have hp_get : w.getD p 0 = m - 1 := EF.idx_get w (m - 1) hm1_mem
          have hp_ge4 : 4 ≤ p := by
            by_contra h; push Not at h
            match p with
            | 0 => omega
            | 1 => omega
            | 2 => omega
            | 3 => omega
            | _ + 4 => omega
          exact hw.1.1.1.1.1.2.1 2 p (by omega) (by rw [hf.1]; omega) ⟨by omega, by change w.getD p 0 + 1 < w.getD 3 0; omega⟩
    have hlow_inc : ∀ i j, 4 ≤ i → i < j → j < n →
        w.getD i 0 < m → w.getD j 0 < m → w.getD i 0 < w.getD j 0 := by
      intro i j hi4 hij hjn hwi hwj
      by_contra hle; push Not at hle
      have hne : w.getD i 0 ≠ w.getD j 0 := by
        intro h; have := EF.g_inj w hf.2.1 i j (by omega) (by omega) h; omega
      exact hw.1.1.1.1.1.2.2 ⟨2, i, j, by omega, by omega, by omega, by omega, by omega⟩
    have hhi_inc : ∀ i j, 4 ≤ i → i < j → j < n →
        m < w.getD i 0 → m < w.getD j 0 → w.getD i 0 < w.getD j 0 := by
      intro i j hi4 hij hjn hwi hwj
      by_contra hle; push Not at hle
      have hne : w.getD i 0 ≠ w.getD j 0 := by
        intro h; have := EF.g_inj w hf.2.1 i j (by omega) (by omega) h; omega
      exact hw.1.1.1.1.2 ⟨0, 1, 2, i, j,
        by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩
    have hn5 : 5 ≤ n := by omega
    have hlast_lt_m : w.getD (n - 1) 0 < m := by
      by_contra hge; push Not at hge
      have hne2 : w.getD (n - 1) 0 ≠ m := by
        intro h; have := EF.g_inj w hf.2.1 (n - 1) 2 (by omega) (by omega) h; omega
      have hlast_gt : m < w.getD (n - 1) 0 := by omega
      have hlast_lt_n : w.getD (n - 1) 0 < n := by
        have h1 := ((hf.2.2 _).mp (EF.g_mem w (n - 1) (by omega))).2
        have hne := hw.1.1.2; omega
      have hn_mem : n ∈ w := (hf.2.2 n).mpr ⟨by omega, le_rfl⟩
      set pn := w.idxOf n
      have hpn_lt : pn < n := by rw [← hf.1]; exact EF.idx_lt w n hn_mem
      have hpn_get : w.getD pn 0 = n := EF.idx_get w n hn_mem
      have hpn_ne : pn ≠ n - 1 := by intro h; rw [h] at hpn_get; exact hw.1.1.2 hpn_get
      have hpn_ge4 : 4 ≤ pn := by
        by_contra h; push Not at h
        match pn with
        | 0 => omega
        | 1 => omega
        | 2 => omega
        | 3 => omega
        | _ + 4 => omega
      have := hhi_inc pn (n - 1) hpn_ge4 (by omega) (by omega) (by omega) hlast_gt
      omega
    have hlast_eq : w.getD (n - 1) 0 = m - 1 := by
      have hm1_mem : m - 1 ∈ w := (hf.2.2 (m - 1)).mpr ⟨by omega, by omega⟩
      set p := w.idxOf (m - 1)
      have hp_lt : p < n := by rw [← hf.1]; exact EF.idx_lt w (m - 1) hm1_mem
      have hp_get : w.getD p 0 = m - 1 := EF.idx_get w (m - 1) hm1_mem
      have hp_ge4 : 4 ≤ p := by
        by_contra h; push Not at h
        match p with
        | 0 => omega
        | 1 => omega
        | 2 => omega
        | 3 => omega
        | _ + 4 => omega
      by_cases hpn : p = n - 1
      · rw [← hpn]; exact hp_get
      · have := hlow_inc p (n - 1) hp_ge4 (by omega) (by omega) (by omega) hlast_lt_m
        omega
    have hmid_after : ∀ i j, 4 ≤ i → i < j → j < n →
        k < w.getD i 0 → w.getD i 0 < m → w.getD j 0 < m ∧ k < w.getD j 0 := by
      intro i j hi4 hij hjn hwi1 hwi2
      have hwj_lt : w.getD j 0 < m := by
        by_contra hge; push Not at hge
        have hne2 : w.getD j 0 ≠ m := by
          intro h; have := EF.g_inj w hf.2.1 j 2 (by omega) (by omega) h; omega
        have hj_lt : j < n - 1 := by
          by_contra h; have : j = n - 1 := by omega
          rw [this] at hge; omega
        have hwi_ne : w.getD i 0 ≠ m - 1 := by
          intro h; have := EF.g_inj w hf.2.1 i (n - 1) (by omega) (by omega) (by omega); omega
        exact hw.1.1.1.1.2 ⟨0, 1, i, j, n - 1,
          by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega⟩
      have := hlow_inc i j hi4 hij hjn hwi2 hwj_lt
      exact ⟨hwj_lt, by omega⟩
    set r := m - k - 1
    have hr1 : 1 ≤ r := by omega
    have hr2 : r ≤ n - 4 := by omega

    set M := (Finset.Ico 4 n).filter (fun i => k < w.getD i 0 ∧ w.getD i 0 < m)
    have hM_spec := EF.strictly_inc_eq_rank (n := n) (a := k + 1) (b := m) (w := w) (S := M)
      (fun i hi => by simp only [M, Finset.mem_filter, Finset.mem_Ico] at hi; omega)
      (fun i hi => by simp only [M, Finset.mem_filter] at hi; omega)
      (fun x hx1 hx2 => by
        have hx_mem : x ∈ w := (hf.2.2 x).mpr ⟨by omega, by omega⟩
        refine ⟨w.idxOf x, ?_, EF.idx_get w x hx_mem⟩
        have hlt : w.idxOf x < n := by rw [← hf.1]; exact EF.idx_lt w x hx_mem
        have hget : w.getD (w.idxOf x) 0 = x := EF.idx_get w x hx_mem
        simp only [M, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨?_, hlt⟩, by omega, by omega⟩
        by_contra h; push Not at h
        interval_cases hpx : w.idxOf x <;> omega)
      (fun i hi j hj hij => by
        simp only [M, Finset.mem_filter, Finset.mem_Ico] at hi hj
        exact hlow_inc i j hi.1.1 hij hj.1.2 hi.2.2 hj.2.2)
    have hM_eq : M = Finset.Ico (n - r) n := by
      have hup : ∀ i ∈ M, ∀ j, i < j → j < n → j ∈ M := by
        intro i hi j hij hjn
        simp only [M, Finset.mem_filter, Finset.mem_Ico] at hi ⊢
        have ⟨h1, h2⟩ := hmid_after i j hi.1.1 hij hjn hi.2.1 hi.2.2
        exact ⟨⟨by omega, hjn⟩, h2, h1⟩
      have hsub : M ⊆ Finset.Ico (n - r) n := by
        intro i hi
        simp only [Finset.mem_Ico]
        have hi_lt : i < n := (Finset.mem_Ico.mp (Finset.mem_of_mem_filter _ hi)).2
        refine ⟨?_, hi_lt⟩
        have hI : Finset.Ico i n ⊆ M := by
          intro j hj
          simp only [Finset.mem_Ico] at hj
          rcases eq_or_lt_of_le hj.1 with rfl | hlt
          · exact hi
          · exact hup i hi j hlt hj.2
        have hle := Finset.card_le_card hI
        rw [Nat.card_Ico, hM_spec.1] at hle
        omega
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Nat.card_Ico, hM_spec.1]; omega)
    set S := (Finset.Ico 4 (n - r)).filter (fun i => w.getD i 0 < k)
    have hS_spec := EF.strictly_inc_eq_rank (n := n) (a := 3) (b := k) (w := w) (S := S)
      (fun i hi => by simp only [S, Finset.mem_filter, Finset.mem_Ico] at hi; omega)
      (fun i hi => by
        simp only [S, Finset.mem_filter, Finset.mem_Ico] at hi
        have h1 := ((hf.2.2 _).mp (EF.g_mem w i (by omega))).1
        have hne1 : w.getD i 0 ≠ 1 := by
          intro h; have := EF.g_inj w hf.2.1 i 1 (by omega) (by omega) (by omega); omega
        have hne2 : w.getD i 0 ≠ 2 := by
          intro h; have := EF.g_inj w hf.2.1 i 3 (by omega) (by omega) (by omega); omega
        omega)
      (fun x hx1 hx2 => by
        have hx_mem : x ∈ w := (hf.2.2 x).mpr ⟨by omega, by omega⟩
        refine ⟨w.idxOf x, ?_, EF.idx_get w x hx_mem⟩
        have hlt : w.idxOf x < n := by rw [← hf.1]; exact EF.idx_lt w x hx_mem
        have hget : w.getD (w.idxOf x) 0 = x := EF.idx_get w x hx_mem
        have hi4 : 4 ≤ w.idxOf x := by
          by_contra h; push Not at h
          interval_cases hpx : w.idxOf x <;> omega
        have hnotM : w.idxOf x ∉ M := by
          simp only [M, Finset.mem_filter, Finset.mem_Ico]; omega
        rw [hM_eq, Finset.mem_Ico] at hnotM
        simp only [S, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hi4, by omega⟩, by omega⟩)
      (fun i hi j hj hij => by
        simp only [S, Finset.mem_filter, Finset.mem_Ico] at hi hj
        exact hlow_inc i j hi.1.1 hij (by omega) (by omega) (by omega))
    set T := (Finset.Ico 4 (n - r)).filter (· ∉ S)
    have hT_spec := EF.strictly_inc_eq_rank (n := n) (a := m + 1) (b := n + 1) (w := w) (S := T)
      (fun i hi => by simp only [T, Finset.mem_filter, Finset.mem_Ico] at hi; omega)
      (fun i hi => by
        simp only [T, S, Finset.mem_filter, Finset.mem_Ico] at hi
        have h2 := ((hf.2.2 _).mp (EF.g_mem w i (by omega))).2
        have hge : k ≤ w.getD i 0 := by by_contra h; push Not at h; exact hi.2 ⟨hi.1, h⟩
        have hne0 : w.getD i 0 ≠ k := by
          intro h; have := EF.g_inj w hf.2.1 i 0 (by omega) (by omega) h; omega
        have hne2 : w.getD i 0 ≠ m := by
          intro h; have := EF.g_inj w hf.2.1 i 2 (by omega) (by omega) h; omega
        have hnotM : i ∉ M := by rw [hM_eq, Finset.mem_Ico]; omega
        simp only [M, Finset.mem_filter, Finset.mem_Ico] at hnotM
        omega)
      (fun x hx1 hx2 => by
        have hx_mem : x ∈ w := (hf.2.2 x).mpr ⟨by omega, by omega⟩
        refine ⟨w.idxOf x, ?_, EF.idx_get w x hx_mem⟩
        have hlt : w.idxOf x < n := by rw [← hf.1]; exact EF.idx_lt w x hx_mem
        have hget : w.getD (w.idxOf x) 0 = x := EF.idx_get w x hx_mem
        have hi4 : 4 ≤ w.idxOf x := by
          by_contra h; push Not at h
          interval_cases hpx : w.idxOf x <;> omega
        have hnotM : w.idxOf x ∉ M := by
          simp only [M, Finset.mem_filter, Finset.mem_Ico]; omega
        rw [hM_eq, Finset.mem_Ico] at hnotM
        simp only [T, S, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hi4, by omega⟩, fun h => by omega⟩)
      (fun i hi j hj hij => by
        simp only [T, S, Finset.mem_filter, Finset.mem_Ico] at hi hj
        have hwi : m < w.getD i 0 := by
          have hge : k ≤ w.getD i 0 := by by_contra h; push Not at h; exact hi.2 ⟨hi.1, h⟩
          have hne0 : w.getD i 0 ≠ k := by intro h; have := EF.g_inj w hf.2.1 i 0 (by omega) (by omega) h; omega
          have hne2 : w.getD i 0 ≠ m := by intro h; have := EF.g_inj w hf.2.1 i 2 (by omega) (by omega) h; omega
          have hnotM : i ∉ M := by rw [hM_eq, Finset.mem_Ico]; omega
          simp only [M, Finset.mem_filter, Finset.mem_Ico] at hnotM; omega
        have hwj : m < w.getD j 0 := by
          have hge : k ≤ w.getD j 0 := by by_contra h; push Not at h; exact hj.2 ⟨hj.1, h⟩
          have hne0 : w.getD j 0 ≠ k := by intro h; have := EF.g_inj w hf.2.1 j 0 (by omega) (by omega) h; omega
          have hne2 : w.getD j 0 ≠ m := by intro h; have := EF.g_inj w hf.2.1 j 2 (by omega) (by omega) h; omega
          have hnotM : j ∉ M := by rw [hM_eq, Finset.mem_Ico]; omega
          simp only [M, Finset.mem_filter, Finset.mem_Ico] at hnotM; omega
        exact hhi_inc i j hi.1.1 hij (by omega) hwi hwj)
    refine ⟨hk3, hr1, hr2, ?_⟩
    apply List.ext_getElem (by rw [hf.1]; simp [EF.formH2Some])
    intro i hi1 hi2
    rw [← EF.g_eq w i hi1, ← EF.g_eq (EF.formH2Some n r S) i hi2]
    have hget : (EF.formH2Some n r S).getD i 0 = EF.valH2Some n r S i := by
      simp [EF.formH2Some, List.getD_eq_getElem?_getD, show i < n by omega]
    rw [hget]; unfold EF.valH2Some
    have hS_card : S.card + 3 = k := by omega
    dsimp only
    split_ifs with c0 c1 c2 c3 cr cS
    · subst c0; omega
    · subst c1; exact hw1
    · subst c2; omega
    · subst c3; exact hw3
    · exact hS_spec.2 i cS
    · have hiT : i ∈ T := by simp [T, cS]; omega
      have hval := hT_spec.2 i hiT
      have hrk : EF.rankIn T i = EF.rankOut 4 S i := by
        unfold EF.rankIn EF.rankOut
        congr 1; ext x
        simp only [T, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨⟨h1, _⟩, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩
      omega
    · have hiM : i ∈ M := by rw [hM_eq, Finset.mem_Ico]; omega
      have hval := hM_spec.2 i hiM
      have hrk : EF.rankIn M i = i - (n - r) := by
        unfold EF.rankIn
        rw [hM_eq, show (Finset.Ico (n - r) n).filter (· < i) = Finset.Ico (n - r) i by
          ext x; simp only [Finset.mem_filter, Finset.mem_Ico]; omega, Nat.card_Ico]
      omega

lemma EF.sum_pow_two_sub (d : ℕ) :
    1 + ∑ r ∈ Finset.Icc 1 d, 2 ^ (d - r) = 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : Finset.Icc 1 (d + 1) = insert 1 ((Finset.Icc 1 d).map ⟨(· + 1), Nat.succ_injective⟩) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hx : x = 1
        · exact Or.inl hx
        · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, show d + 1 - 1 = d by omega]
    have hsub : ∀ r ∈ Finset.Icc 1 d, 2 ^ (d + 1 - (r + 1)) = 2 ^ (d - r) := by
      intro r _; congr 1; omega
    rw [Finset.sum_congr rfl hsub, pow_succ]
    omega

lemma EF.H2_ncard (n : ℕ) (hn : 4 ≤ n) : (EF.H2 n).ncard = 2 ^ (n - 4) := by
  set P0 : Finset (ℕ × Finset ℕ) :=
    ((Finset.Icc 1 (n - 4)).sigma (fun r => (Finset.Ico 4 (n - r)).powerset)).map
      ⟨fun p => (p.1, p.2), fun a b h => by
        rcases a with ⟨r1, S1⟩; rcases b with ⟨r2, S2⟩
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
  set P : Finset (Option (ℕ × Finset ℕ)) :=
    insert none (P0.map ⟨some, Option.some_injective _⟩)
  have hP_card : P.card = 2 ^ (n - 4) := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, Finset.card_map,
      Finset.card_sigma]
    have hcongr : ∀ r ∈ Finset.Icc 1 (n - 4),
        ((Finset.Ico 4 (n - r)).powerset).card = 2 ^ ((n - 4) - r) := by
      intro r hr
      rw [Finset.card_powerset, Nat.card_Ico]; congr 1; omega
    rw [Finset.sum_congr rfl hcongr, Nat.add_comm]; exact EF.sum_pow_two_sub (n - 4)
  rw [← hP_card, ← Set.ncard_coe_finset]
  symm
  let g : List ℕ → Option (ℕ × Finset ℕ) := fun w =>
    if w.getD 0 0 = 2 then none
    else
      let k := w.getD 0 0
      let r := w.getD 2 0 - k - 1
      some (r, (Finset.Ico 4 (n - r)).filter (fun i => w.getD i 0 < k))
  refine EF.ncard_bij (P : Set (Option (ℕ × Finset ℕ))) (EF.H2 n) P.finite_toSet
    (EF.formH2 n) g ?_ ?_ ?_ ?_
  · rintro (_ | ⟨r, S⟩) hp
    · exact EF.formH2None_mem_H2 hn
    · simp only [P, P0, Finset.mem_coe, Finset.mem_insert, Finset.mem_map, Finset.mem_sigma,
        Finset.mem_Icc, Finset.mem_powerset, reduceCtorEq, false_or] at hp
      obtain ⟨p1, ⟨⟨r', S'⟩, ⟨⟨hr1, hr2⟩, hS'⟩, hp1⟩, hp2⟩ := hp
      change (r', S') = p1 at hp1; subst hp1
      change some (r', S') = some (r, S) at hp2
      obtain ⟨hr_eq, hS_eq⟩ := Prod.mk.inj (Option.some.inj hp2)
      subst r' S'
      dsimp only at hr1 hr2 hS'
      exact EF.formH2Some_mem_H2 hn hr1 hr2 hS'
  · intro w hw
    rcases EF.H2_classify hn hw with ⟨hk2, _⟩ | ⟨hk3, hr1, hr2, _⟩
    · simp only [g, hk2, ↓reduceIte, P, Finset.mem_coe, Finset.mem_insert, true_or]
    · simp only [g, show w.getD 0 0 ≠ 2 by omega, ↓reduceIte, P, P0, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_powerset,
        reduceCtorEq, false_or]
      set k := w.getD 0 0
      set r := w.getD 2 0 - k - 1
      refine ⟨(r, (Finset.Ico 4 (n - r)).filter (fun i => w.getD i 0 < k)),
        ⟨⟨r, (Finset.Ico 4 (n - r)).filter (fun i => w.getD i 0 < k)⟩,
          ⟨⟨hr1, hr2⟩, Finset.filter_subset _ _⟩, rfl⟩, rfl⟩
  · rintro (_ | ⟨r, S⟩) hp
    · have h0 : (EF.formH2None n).getD 0 0 = 2 := by
        simp [EF.formH2None, List.getD_eq_getElem?_getD, show 0 < n by omega, EF.valH2None]
      simp only [EF.formH2, g, h0, ↓reduceIte]
    · simp only [P, P0, Finset.mem_coe, Finset.mem_insert, Finset.mem_map, Finset.mem_sigma,
        Finset.mem_Icc, Finset.mem_powerset, reduceCtorEq, false_or] at hp
      obtain ⟨p1, ⟨⟨r', S'⟩, ⟨⟨hr1, hr2⟩, hS'⟩, hp1⟩, hp2⟩ := hp
      change (r', S') = p1 at hp1; subst hp1
      change some (r', S') = some (r, S) at hp2
      obtain ⟨hr_eq, hS_eq⟩ := Prod.mk.inj (Option.some.inj hp2)
      subst r' S'
      dsimp only at hr1 hr2 hS'
      have h0 : (EF.formH2Some n r S).getD 0 0 = S.card + 3 := by
        simp [EF.formH2Some, List.getD_eq_getElem?_getD, show 0 < n by omega, EF.valH2Some]
      have h2 : (EF.formH2Some n r S).getD 2 0 = S.card + 3 + r + 1 := by
        simp [EF.formH2Some, List.getD_eq_getElem?_getD, show 2 < n by omega, EF.valH2Some]
      simp only [EF.formH2, g, h0, h2, show S.card + 3 ≠ 2 by omega, ↓reduceIte,
        show S.card + 3 + r + 1 - (S.card + 3) - 1 = r by omega]
      congr 1; refine Prod.ext rfl ?_
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2'⟩, hlt⟩
        have hgi : (EF.formH2Some n r S).getD i 0 = EF.valH2Some n r S i := by
          simp [EF.formH2Some, List.getD_eq_getElem?_getD, show i < n by omega]
        rw [hgi] at hlt; unfold EF.valH2Some at hlt
        simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
          show i ≠ 3 by omega, h2', ↓reduceIte] at hlt
        by_contra hni; simp only [hni, ↓reduceIte] at hlt; omega
      · intro hiS
        have hiI := Finset.mem_Ico.mp (hS' hiS)
        refine ⟨hiI, ?_⟩
        have hgi : (EF.formH2Some n r S).getD i 0 = EF.valH2Some n r S i := by
          simp [EF.formH2Some, List.getD_eq_getElem?_getD, show i < n by omega]
        rw [hgi]; unfold EF.valH2Some
        simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
          show i ≠ 3 by omega, hiI.2, hiS, ↓reduceIte]
        have := EF.rankIn_lt_card hiS; omega
  · intro w hw
    rcases EF.H2_classify hn hw with ⟨hk2, heq⟩ | ⟨hk3, _, _, heq⟩
    · simp only [g, hk2, ↓reduceIte, EF.formH2]; exact heq.symm
    · simp only [g, show w.getD 0 0 ≠ 2 by omega, ↓reduceIte, EF.formH2]; exact heq.symm

lemma EF.Nset_ncard (n : ℕ) (hn : 4 ≤ n) : (EF.Nset n).ncard = 2 ^ (n - 3) := by
  have h := EF.ncard_split (EF.Nset n) (fun w => w.getD 2 0 = w.getD 0 0 + 1) (EF.Nset_finite n)
  change (EF.Nset n).ncard = (EF.H1 n).ncard + (EF.H2 n).ncard at h
  rw [h, EF.H1_ncard n hn, EF.H2_ncard n hn, show n - 3 = (n - 4) + 1 by omega, pow_succ]
  omega

theorem EF.AvB_ncard (n : ℕ) (hn : 1 ≤ n) :
    (EF.AvB n).ncard = 2 ^ n - Nat.choose n 2 - 1 :=
  EF.AvB_ncard_of_Nset EF.Nset_ncard n hn

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  exact ⟨by rw [EF.avoidersA_eq]; exact EF.AvA_ncard n hn,
         by rw [EF.avoidersB_eq]; exact EF.AvB_ncard n hn⟩
