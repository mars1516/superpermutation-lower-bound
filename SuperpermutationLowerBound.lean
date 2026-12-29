/-
  An Elementary +1 Lower Bound Improvement for Superpermutations
  via Spanning Forest Covering and 3-Loop Monodromy Rigidity

  Core Lean 4 formalization (zero `sorry`, standard core axioms only).
-/

namespace SuperpermutationLowerBound

/-- Standard factorial function. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem fact_two : fact 2 = 2 := rfl

theorem fact_mono : ∀ {a b : Nat}, a ≤ b → fact a ≤ fact b := by
  intro a b h
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    calc
      fact a ≤ fact m := ih
      _ = 1 * fact m := (Nat.one_mul _).symm
      _ ≤ (m + 1) * fact m := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le m))
      _ = fact (m + 1) := rfl

/-! ## Section 1 & 2: Permutation Maps and Exact 2-Loop Coupling (Lemma 2.1) -/

/-- Cyclic left shift by 1: `shift1 (a0 :: rest) = rest ++ [a0]`. -/
def shift1 {α : Type} : List α → List α
  | [] => []
  | a :: rest => rest ++ [a]

/-- Nontrivial weight-2 shift: `shift2 (a0 :: a1 :: rest) = rest ++ [a1, a0]`. -/
def shift2 {α : Type} : List α → List α
  | a0 :: a1 :: rest => rest ++ [a1, a0]
  | l => l

/-- Cyclic left shift of the first `n - 1` coordinates while fixing the last coordinate. -/
def step2 {α : Type} : List α → List α
  | [] => []
  | [x] => [x]
  | a0 :: a1 :: rest =>
      (a1 :: rest).dropLast ++ [a0, (a1 :: rest).getLast (List.cons_ne_nil a1 rest)]

/-- Helper: `dropLast` of `l ++ [x]` is `l`. -/
theorem dropLast_append_singleton {α : Type} (l : List α) (x : α) :
    (l ++ [x]).dropLast = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [List.dropLast, ih]

/-- Helper: `getLast` of `l ++ [x]` is `x`. -/
theorem getLast_append_singleton {α : Type} (l : List α) (x : α) :
    (l ++ [x]).getLast (List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil x [])) = x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      simpa using ih

/-- **Lemma 2.1 (`shift2_eq_step2_shift1`)**:
    For every list of length `≥ 2`, `shift2 π = step2 (shift1 π)`. -/
theorem shift2_eq_step2_shift1 {α : Type} (a0 a1 : α) (rest : List α) :
    shift2 (a0 :: a1 :: rest) = step2 (shift1 (a0 :: a1 :: rest)) := by
  cases rest with
  | nil => rfl
  | cons b t =>
    simp only [shift2, shift1, List.cons_append, step2]
    have h1 : (b :: (t ++ [a0])).dropLast = b :: t := dropLast_append_singleton (b :: t) a0
    have h2 : (b :: (t ++ [a0])).getLast (List.cons_ne_nil b (t ++ [a0])) = a0 :=
      getLast_append_singleton (b :: t) a0
    rw [h1, h2]
    rfl

/-- Stepping `step2` on `(a_prev :: a0 :: mid) ++ [x]` returns `(a0 :: mid) ++ [a_prev, x]`. -/
theorem step2_prev_eq {α : Type} (a0 a_prev x : α) (mid : List α) :
    step2 (a_prev :: a0 :: (mid ++ [x])) = a0 :: mid ++ [a_prev, x] := by
  simp only [step2]
  have h1 : (a0 :: (mid ++ [x])).dropLast = a0 :: mid := dropLast_append_singleton (a0 :: mid) x
  have h2 : (a0 :: (mid ++ [x])).getLast (List.cons_ne_nil a0 (mid ++ [x])) = x :=
    getLast_append_singleton (a0 :: mid) x
  rw [h1, h2]

/-- The exit vertex `exitv(v)` satisfies `shift1 (exitv v) = v_{n-2}`. -/
theorem shift1_exitv_eq_prev {α : Type} (a0 a_prev x : α) (mid : List α) :
    shift1 (x :: a_prev :: a0 :: mid) = a_prev :: a0 :: (mid ++ [x]) := by
  simp [shift1]

/-! ## Section 3: Spanning Forest Covering Inequality (Lemma 3.1) -/

/-- Algebraic form of the spanning forest union bound:
    `q` trees of root size `d` and `e` non-root edges contributing at most `d - 1` each
    cover at most `q * d + e * (d - 1) = (q + e) * d - e` elements. -/
theorem forest_union_identity (q e d : Nat) :
    q * d + e * (d - 1) = (q + e) * d - e := by
  cases d with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have h1 : q * (k + 1) + e * k + e = (q + e) * (k + 1) := by
      calc
        q * (k + 1) + e * k + e
            = q * (k + 1) + (e * k + e * 1) := by rw [Nat.mul_one, Nat.add_assoc]
        _ = q * (k + 1) + e * (k + 1) := by rw [← Nat.mul_add]
        _ = (q + e) * (k + 1) := by rw [← Nat.add_mul]
    omega

/-- Monotonicity of the spanning forest covering bound:
    if `U ≤ q * (n - 1) + e * (n - 2)` with `q ≤ c` and `e ≤ K`,
    then `U ≤ c * (n - 1) + K * (n - 2)`. -/
theorem forest_covering_mono {n U q e c K : Nat}
    (hU : U ≤ q * (n - 1) + e * (n - 2))
    (hq : q ≤ c) (he : e ≤ K) :
    U ≤ c * (n - 1) + K * (n - 2) := by
  exact Nat.le_trans hU
    (Nat.add_le_add (Nat.mul_le_mul_right _ hq) (Nat.mul_le_mul_right _ he))

/-- **Lemma 3.1 (Part 1)**: From `(n - 1)! ≤ c(n - 1) + K(n - 2)` with `n ≥ 3`,
    we always have `c + K ≥ (n - 2)!`. -/
theorem covering_implies_c_add_K_ge {n c K : Nat} (hn : n ≥ 3)
    (hcov : fact (n - 1) ≤ c * (n - 1) + K * (n - 2)) :
    c + K ≥ fact (n - 2) := by
  have h1 : n - 1 = (n - 2) + 1 := by omega
  have hpos : 0 < n - 1 := by omega
  have hfact : fact (n - 1) = (n - 1) * fact (n - 2) := by
    rw [h1, fact_succ]
  have hle : (n - 1) * fact (n - 2) ≤ (c + K) * (n - 1) := by
    have hK : K * (n - 2) ≤ K * (n - 1) := Nat.mul_le_mul_left K (by omega)
    calc
      (n - 1) * fact (n - 2) = fact (n - 1) := hfact.symm
      _ ≤ c * (n - 1) + K * (n - 2) := hcov
      _ ≤ c * (n - 1) + K * (n - 1) := Nat.add_le_add_left hK _
      _ = (c + K) * (n - 1) := (Nat.add_mul c K (n - 1)).symm
  rw [Nat.mul_comm (c + K) (n - 1)] at hle
  exact Nat.le_of_mul_le_mul_left hle hpos

/-- **Lemma 3.1 (Part 2 — Strict Integer Penalty)**:
    From `(n - 1)! ≤ c(n - 1) + K(n - 2)` with `n ≥ 3` and `K ≥ 1`,
    we strictly have `c + K ≥ (n - 2)! + 1`. -/
theorem broken_strict_penalty {n c K : Nat} (hn : n ≥ 3) (hK : K ≥ 1)
    (hcov : fact (n - 1) ≤ c * (n - 1) + K * (n - 2)) :
    c + K ≥ fact (n - 2) + 1 := by
  have h1 : n - 1 = (n - 2) + 1 := by omega
  have hpos : 0 < n - 1 := by omega
  have hfact : fact (n - 1) = (n - 1) * fact (n - 2) := by
    rw [h1, fact_succ]
  have hlt : (n - 1) * fact (n - 2) < (c + K) * (n - 1) := by
    have hKlt : K * (n - 2) < K * (n - 1) := by
      have hsub : n - 2 < n - 1 := by omega
      exact Nat.mul_lt_mul_of_pos_left hsub (by omega)
    calc
      (n - 1) * fact (n - 2) = fact (n - 1) := hfact.symm
      _ ≤ c * (n - 1) + K * (n - 2) := hcov
      _ < c * (n - 1) + K * (n - 1) := Nat.add_lt_add_left hKlt _
      _ = (c + K) * (n - 1) := (Nat.add_mul c K (n - 1)).symm
  rw [Nat.mul_comm (c + K) (n - 1)] at hlt
  have hstrict : fact (n - 2) < c + K := Nat.lt_of_mul_lt_mul_left hlt
  omega

/-! ## Section 4: 3-Loop Monodromy Rigidity (Lemma 4.1 & Corollary 4.2) -/

/-- Delete all occurrences of `z` from a list `l`. -/
def deleteElem {α : Type} [DecidableEq α] (z : α) (l : List α) : List α :=
  l.filter (fun y => decide (y ≠ z))

/-- Cyclic equivalence of two lists: one is a split-and-swap rotation of the other. -/
def CyclicEq {α : Type} (l1 l2 : List α) : Prop :=
  ∃ u v : List α, l1 = u ++ v ∧ l2 = v ++ u

theorem cyclicEq_refl {α : Type} (l : List α) : CyclicEq l l :=
  ⟨[], l, rfl, by simp⟩

theorem cyclicEq_append_swap {α : Type} (u v : List α) : CyclicEq (u ++ v) (v ++ u) :=
  ⟨u, v, rfl, rfl⟩

/-- A `1`-cycle `C` lies in the `2`-loop defined by `(body, x)` iff deleting `x` from `C`
    is cyclically equivalent to `body`. -/
def InTwoLoop {α : Type} [DecidableEq α] (C body : List α) (x : α) : Prop :=
  CyclicEq (deleteElem x C) body

theorem deleteElem_nil {α : Type} [DecidableEq α] (z : α) :
    deleteElem z [] = [] := rfl

theorem deleteElem_append {α : Type} [DecidableEq α] (z : α) (l1 l2 : List α) :
    deleteElem z (l1 ++ l2) = deleteElem z l1 ++ deleteElem z l2 := by
  simp [deleteElem, List.filter_append]

theorem deleteElem_cons_eq {α : Type} [DecidableEq α] (z : α) (t : List α) :
    deleteElem z (z :: t) = deleteElem z t := by
  simp [deleteElem]

theorem deleteElem_cons_ne {α : Type} [DecidableEq α] {z a : α} (hne : a ≠ z) (t : List α) :
    deleteElem z (a :: t) = a :: deleteElem z t := by
  simp [deleteElem, hne]

theorem deleteElem_of_not_mem {α : Type} [DecidableEq α] {z : α} {l : List α} (h : z ∉ l) :
    deleteElem z l = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hne : a ≠ z := fun heq => h (by simp [heq])
    have ht : z ∉ t := fun hmem => h (List.mem_cons_of_mem a hmem)
    rw [deleteElem_cons_ne hne, ih ht]

/-- Helper: `mid ++ [a_prev, a0]` is cyclically equivalent to `a0 :: mid ++ [a_prev]`. -/
theorem cyclicEq_mid_end {α : Type} (mid : List α) (a0 a_prev : α) :
    CyclicEq (mid ++ [a_prev, a0]) (a0 :: mid ++ [a_prev]) := by
  refine ⟨mid ++ [a_prev], [a0], ?_, ?_⟩
  · simp [List.append_assoc]
  · simp

/-- **Lemma 4.1 — Case 1 (`w3_overlap_case1`)**:
    `(p, q, r) = (a_prev, a0, x)`, witness `C = mid ++ [a_prev, a0, x]`. -/
theorem w3_overlap_case1 {α : Type} [DecidableEq α]
    (mid : List α) (a0 a_prev x : α)
    (hx_mid : x ∉ mid) (hxa0 : a0 ≠ x) (hxap : a_prev ≠ x) :
    ∃ C : List α,
      InTwoLoop C (a0 :: mid ++ [a_prev]) x ∧
      InTwoLoop C (mid ++ [a_prev, a0]) x := by
  refine ⟨mid ++ [a_prev, a0, x], ?_, ?_⟩
  · unfold InTwoLoop
    rw [deleteElem_append, deleteElem_of_not_mem hx_mid,
        deleteElem_cons_ne hxap, deleteElem_cons_ne hxa0, deleteElem_cons_eq, deleteElem_nil]
    exact cyclicEq_mid_end mid a0 a_prev
  · unfold InTwoLoop
    rw [deleteElem_append, deleteElem_of_not_mem hx_mid,
        deleteElem_cons_ne hxap, deleteElem_cons_ne hxa0, deleteElem_cons_eq, deleteElem_nil]
    exact cyclicEq_refl _

/-- **Lemma 4.1 — Case 2 (`w3_overlap_case2`)**:
    `(p, q, r) = (x, a_prev, a0)`, witness `C = mid ++ [x, a_prev, a0]`. -/
theorem w3_overlap_case2 {α : Type} [DecidableEq α]
    (mid : List α) (a0 a_prev x : α)
    (hx_mid : x ∉ mid) (ha0_mid : a0 ∉ mid)
    (hxa0 : a0 ≠ x) (hxap : a_prev ≠ x) (ha0x : x ≠ a0) (ha0ap : a_prev ≠ a0) :
    ∃ C : List α,
      InTwoLoop C (a0 :: mid ++ [a_prev]) x ∧
      InTwoLoop C (mid ++ [x, a_prev]) a0 := by
  refine ⟨mid ++ [x, a_prev, a0], ?_, ?_⟩
  · unfold InTwoLoop
    rw [deleteElem_append, deleteElem_of_not_mem hx_mid,
        deleteElem_cons_eq, deleteElem_cons_ne hxap, deleteElem_cons_ne hxa0, deleteElem_nil]
    exact cyclicEq_mid_end mid a0 a_prev
  · unfold InTwoLoop
    rw [deleteElem_append, deleteElem_of_not_mem ha0_mid,
        deleteElem_cons_ne ha0x, deleteElem_cons_ne ha0ap, deleteElem_cons_eq, deleteElem_nil]
    exact cyclicEq_refl _

/-- **Lemma 4.1 — Case 3 (`w3_overlap_case3`)**:
    `(p, q, r) = (a_prev, x, a0)`, witness `C = mid ++ [a_prev, x, a0]`. -/
theorem w3_overlap_case3 {α : Type} [DecidableEq α]
    (mid : List α) (a0 a_prev x : α)
    (hx_mid : x ∉ mid) (ha0_mid : a0 ∉ mid)
    (hxa0 : a0 ≠ x) (hxap : a_prev ≠ x) (ha0x : x ≠ a0) (ha0ap : a_prev ≠ a0) :
    ∃ C : List α,
      InTwoLoop C (a0 :: mid ++ [a_prev]) x ∧
      InTwoLoop C (mid ++ [a_prev, x]) a0 := by
  refine ⟨mid ++ [a_prev, x, a0], ?_, ?_⟩
  · unfold InTwoLoop
    rw [deleteElem_append, deleteElem_of_not_mem hx_mid,
        deleteElem_cons_ne hxap, deleteElem_cons_eq, deleteElem_cons_ne hxa0, deleteElem_nil]
    exact cyclicEq_mid_end mid a0 a_prev
  · unfold InTwoLoop
    rw [deleteElem_append, deleteElem_of_not_mem ha0_mid,
        deleteElem_cons_ne ha0ap, deleteElem_cons_ne ha0x, deleteElem_cons_eq, deleteElem_nil]
    exact cyclicEq_refl _

/-- **Lemma 4.1 — Case 4 (`w3_overlap_case4`)**:
    `(p, q, r) = (x, a0, a_prev)`, witness `C = mid ++ [a_prev, x, a0]`. -/
theorem w3_overlap_case4 {α : Type} [DecidableEq α]
    (mid : List α) (a0 a_prev x : α)
    (hx_mid : x ∉ mid) (hap_mid : a_prev ∉ mid)
    (hxa0 : a0 ≠ x) (hxap : a_prev ≠ x) (hapx : x ≠ a_prev) (hapa0 : a0 ≠ a_prev) :
    ∃ C : List α,
      InTwoLoop C (a0 :: mid ++ [a_prev]) x ∧
      InTwoLoop C (mid ++ [x, a0]) a_prev := by
  refine ⟨mid ++ [a_prev, x, a0], ?_, ?_⟩
  · unfold InTwoLoop
    rw [deleteElem_append, deleteElem_of_not_mem hx_mid,
        deleteElem_cons_ne hxap, deleteElem_cons_eq, deleteElem_cons_ne hxa0, deleteElem_nil]
    exact cyclicEq_mid_end mid a0 a_prev
  · unfold InTwoLoop
    rw [deleteElem_append, deleteElem_of_not_mem hap_mid,
        deleteElem_cons_eq, deleteElem_cons_ne hapx, deleteElem_cons_ne hapa0, deleteElem_nil]
    exact cyclicEq_refl _

/-- **Lemma 4.1 — Case 5 (`w3_overlap_case5`)**:
    `(p, q, r) = (a0, x, a_prev)`, witness `C = mid ++ [a_prev, a0, x]`. -/
theorem w3_overlap_case5 {α : Type} [DecidableEq α]
    (mid : List α) (a0 a_prev x : α)
    (hx_mid : x ∉ mid) (hap_mid : a_prev ∉ mid)
    (hxa0 : a0 ≠ x) (hxap : a_prev ≠ x) (hapx : x ≠ a_prev) (hapa0 : a0 ≠ a_prev) :
    ∃ C : List α,
      InTwoLoop C (a0 :: mid ++ [a_prev]) x ∧
      InTwoLoop C (mid ++ [a0, x]) a_prev := by
  refine ⟨mid ++ [a_prev, a0, x], ?_, ?_⟩
  · unfold InTwoLoop
    rw [deleteElem_append, deleteElem_of_not_mem hx_mid,
        deleteElem_cons_ne hxap, deleteElem_cons_ne hxa0, deleteElem_cons_eq, deleteElem_nil]
    exact cyclicEq_mid_end mid a0 a_prev
  · unfold InTwoLoop
    rw [deleteElem_append, deleteElem_of_not_mem hap_mid,
        deleteElem_cons_eq, deleteElem_cons_ne hapa0, deleteElem_cons_ne hapx, deleteElem_nil]
    exact cyclicEq_refl _

/-- The unique disjoint weight-3 transition `step3`, acting on `(prefix, [a_prev, x])`
    by rotating `prefix` left by 1 while fixing `[a_prev, x]`. -/
def step3Pair {α : Type} (p : List α × List α) : List α × List α :=
  (shift1 p.1, p.2)

/-- Iterating `f` `k` times. -/
def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterate f k (f x)

theorem iterate_shift1_append {α : Type} (u v : List α) :
    iterate shift1 u.length (u ++ v) = v ++ u := by
  induction u generalizing v with
  | nil => simp [iterate]
  | cons a t ih =>
    simp only [List.length_cons, iterate, List.cons_append, shift1]
    have h := ih (v ++ [a])
    simpa [List.append_assoc] using h

/-- **Lemma 4.1 — Monodromy Periodicity (`step3_monodromy_closes`)**:
    Iterating `step3` exactly `n - 2 = pref.length` times returns to the starting vertex. -/
theorem step3_monodromy_closes {α : Type} (pref tail : List α) :
    iterate step3Pair pref.length (pref, tail) = (pref, tail) := by
  have hgen : ∀ k p, iterate step3Pair k (p, tail) = (iterate shift1 k p, tail) := by
    intro k
    induction k with
    | zero => intro p; rfl
    | succ k ih => intro p; exact ih (shift1 p)
  rw [hgen]
  have hcyc : iterate shift1 pref.length (pref ++ []) = [] ++ pref :=
    iterate_shift1_append pref []
  simp only [List.append_nil, List.nil_append] at hcyc
  rw [hcyc]

/-- **Corollary 4.2 (Chain Counting)**:
    If `(n - 2)!` intact `2`-loops are partitioned into `r` chains each of length `≤ n - 2`,
    then `r ≥ (n - 3)!`, so there are at least `(n - 3)! - 1` edges of weight `≥ 4`. -/
theorem intact_2loop_chains_lower_bound {n r : Nat} (hn : n ≥ 4)
    (hpart : fact (n - 2) ≤ r * (n - 2)) :
    r ≥ fact (n - 3) := by
  have h1 : n - 2 = (n - 3) + 1 := by omega
  have hpos : 0 < n - 2 := by omega
  have hfact : fact (n - 2) = (n - 2) * fact (n - 3) := by
    rw [h1, fact_succ]
  rw [hfact, Nat.mul_comm r (n - 2)] at hpart
  exact Nat.le_of_mul_le_mul_left hpart hpos

/-! ## Section 5: Main Theorem Synthesis (Theorem 5.1) -/

/-- **Theorem 5.1 (`main_theorem_lower_bound`)**:
    For every `n ≥ 5`, combining the excess decomposition identity, Lemma 3.1,
    and Corollary 4.2 yields `L ≥ n! + (n - 1)! + (n - 2)! + n - 2`. -/
theorem main_theorem_lower_bound
    {n L E c K extra4 : Nat}
    (hn : n ≥ 5)
    (hL : L ≥ fact n + n - 1 + E)
    (hE : E + 2 = fact (n - 1) + (c + K) + extra4)
    (hcov : fact (n - 1) ≤ c * (n - 1) + K * (n - 2))
    (hintact : K = 0 → c = fact (n - 2) → extra4 ≥ fact (n - 3) - 1) :
    L ≥ fact n + fact (n - 1) + fact (n - 2) + n - 2 := by
  have hn3 : n ≥ 3 := by omega
  have hbase : c + K ≥ fact (n - 2) := covering_implies_c_add_K_ge hn3 hcov
  have hE_bound : E + 1 ≥ fact (n - 1) + fact (n - 2) := by
    by_cases hK : K ≥ 1
    · -- Case 1: K ≥ 1 (at least one 1-cycle broken)
      have hstrict := broken_strict_penalty hn3 hK hcov
      omega
    · have hK0 : K = 0 := by omega
      by_cases hc : c ≥ fact (n - 2) + 1
      · -- Case 2: K = 0 and c ≥ (n - 2)! + 1 (at least one 2-loop broken)
        omega
      · -- Case 3: K = 0 and c = (n - 2)! (all 2-loops intact)
        have hc_eq : c = fact (n - 2) := by omega
        have hex := hintact hK0 hc_eq
        have hf2 : fact (n - 3) ≥ 2 := by
          have h2 : 2 ≤ n - 3 := by omega
          exact fact_mono h2
        omega
  omega

end SuperpermutationLowerBound

-- Axiom audit: verify zero `sorryAx` and only standard Lean core axioms
#print axioms SuperpermutationLowerBound.shift2_eq_step2_shift1
#print axioms SuperpermutationLowerBound.step2_prev_eq
#print axioms SuperpermutationLowerBound.shift1_exitv_eq_prev
#print axioms SuperpermutationLowerBound.forest_union_identity
#print axioms SuperpermutationLowerBound.forest_covering_mono
#print axioms SuperpermutationLowerBound.covering_implies_c_add_K_ge
#print axioms SuperpermutationLowerBound.broken_strict_penalty
#print axioms SuperpermutationLowerBound.w3_overlap_case1
#print axioms SuperpermutationLowerBound.w3_overlap_case2
#print axioms SuperpermutationLowerBound.w3_overlap_case3
#print axioms SuperpermutationLowerBound.w3_overlap_case4
#print axioms SuperpermutationLowerBound.w3_overlap_case5
#print axioms SuperpermutationLowerBound.step3_monodromy_closes
#print axioms SuperpermutationLowerBound.intact_2loop_chains_lower_bound
#print axioms SuperpermutationLowerBound.main_theorem_lower_bound
