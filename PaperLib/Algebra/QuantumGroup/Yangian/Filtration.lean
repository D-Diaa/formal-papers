/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.Basic

/-!
# Degree Filtration and Iterated Root-Vector Brackets on the Yangian

This file equips `Yangian A d` with Levendorskii's degree filtration `yangianFiltration` in which
every Drinfeld generator `X⁺_{i, r}`, `X⁻_{i, r}`, and `H_{i, r}` has degree `r`, establishes the
filtered-algebra laws and commutator shift congruences modulo lower filtration degree, constructs
the involutive Chevalley automorphism `chevalleyInvolution`, defines iterated root-vector brackets
`rootBracketPos`, `rootBracketNeg`, and `rootBracketH`, and proves presentation-level decomposition
independence modulo lower filtration degree. General unconditional decomposition independence for
arbitrary finite-type Cartan matrices is proved in `PaperLib.QuantumGroups.Yangian.RootVectors`.

## Main declarations

* `Yangian.Generator.deg`, `Yangian.yangianFiltration`, `Yangian.yangianFiltration_mono`,
  `Yangian.mul_mem_yangianFiltration`, `Yangian.comm_mem_yangianFiltration`,
  `Yangian.exists_mem_yangianFiltration`, `Yangian.iSup_yangianFiltration`,
  `Yangian.yangianFiltration_zero_eq_adjoin`, `Yangian.yangianFiltration_sl2_zero_lt_one`:
  degree filtration $Y(\mathfrak{g})_r$, filtered-algebra properties, exhaustiveness, degree-zero
  subalgebra identification, and nontriviality on `YangianSl2`.
* `Yangian.chevalleyInvolution`, `Yangian.chevalleyInvolution_mem_yangianFiltration`,
  `Yangian.chevalleyInvolution_rootBracketPos`, `Yangian.chevalleyInvolution_rootBracketNeg`:
  involutive Chevalley $\mathbb{C}$-algebra automorphism exchanging $X^+_{i, r}$ and $X^-_{i, r}$
  with sign $(-1)^r$.
* `Yangian.xPos_comm_shift_mem_yangianFiltration`, `Yangian.xNeg_comm_shift_mem_yangianFiltration`,
  `Yangian.hGen_xPos_comm_shift_mem_yangianFiltration`,
  `Yangian.hGen_xNeg_comm_shift_mem_yangianFiltration`,
  `Yangian.xPos_self_comm_mem_yangianFiltration`, `Yangian.xNeg_self_comm_mem_yangianFiltration`,
  `Yangian.xPos_comm_xPos_of_cartan_zero`, `Yangian.xNeg_comm_xNeg_of_cartan_zero`:
  commutator shift congruences from (Y3)/(Y5) and Cartan-zero vanishing from (Y6).
* `Yangian.rootBracketPos`, `Yangian.rootBracketNeg`, `Yangian.rootBracketH`,
  `Yangian.rootBracketH_singleton`, `Yangian.rootBracketPos_mem_yangianFiltration`,
  `Yangian.rootBracketNeg_mem_yangianFiltration`, `Yangian.rootBracketH_mem_yangianFiltration`:
  iterated root-vector brackets $X^\pm_{\alpha, r}$, $H_{\alpha, r}$ and filtration membership.
* `Yangian.rootBracketPos_sub_mem_of_length_le_two`,
  `Yangian.rootBracketNeg_sub_mem_of_length_le_two`,
  `Yangian.rootBracketH_sub_mem_of_length_le_two`,
  `Yangian.rootBracketPos_triple_sub_mem_yangianFiltration`,
  `Yangian.rootBracketNeg_triple_sub_mem_yangianFiltration`,
  `Yangian.rootBracketH_triple_sub_mem_yangianFiltration`,
  `Yangian.rootBracketPos_sub_mem_of_nonadj_zero`,
  `Yangian.rootBracketNeg_sub_mem_of_nonadj_zero`,
  `Yangian.rootBracketH_sub_mem_of_nonadj_zero`,
  `Yangian.rootBracketH_sub_mem_of_rootBracketNeg`: decomposition independence modulo lower
  filtration degree for pairs, triangle-free triples, and nonadjacent-commuting sequences.
-/

public section

namespace Yangian

section Filtration

variable {ι : Type*} {A : Matrix ι ι ℤ} {d : ι → ℂ}

/-- Filtration degree of a Yangian generator: `xPos i r`, `xNeg i r`, and `hGen i r` have
degree `r`. -/
def Generator.deg : Generator ι → ℕ
  | .xPos _ r => r
  | .xNeg _ r => r
  | .hGen _ r => r

@[simp] theorem Generator.deg_xPos (i : ι) (r : ℕ) : (Generator.xPos i r).deg = r := by rfl

@[simp] theorem Generator.deg_xNeg (i : ι) (r : ℕ) : (Generator.xNeg i r).deg = r := by rfl

@[simp] theorem Generator.deg_hGen (i : ι) (r : ℕ) : (Generator.hGen i r).deg = r := by rfl

/-- The `r`-th degree filtration submodule $Y(\mathfrak{g})_r \subseteq Y(\mathfrak{g})$, spanned
over `ℂ` by products of generators of total degree at most `r`. -/
def yangianFiltration (A : Matrix ι ι ℤ) (d : ι → ℂ) (r : ℕ) : Submodule ℂ (Yangian A d) :=
  Submodule.span ℂ
    {x | ∃ L : List (Generator ι), (L.map Generator.deg).sum ≤ r ∧
      x = (L.map (generator A d)).prod}

theorem yangianFiltration_def (A : Matrix ι ι ℤ) (d : ι → ℂ) (r : ℕ) :
    yangianFiltration A d r =
      Submodule.span ℂ {x | ∃ L : List (Generator ι), (L.map Generator.deg).sum ≤ r ∧
        x = (L.map (generator A d)).prod} := by rfl

/-- A product of generators of total degree at most `r` lies in `yangianFiltration A d r`. -/
theorem prod_generator_mem_yangianFiltration {L : List (Generator ι)} {r : ℕ}
    (hL : (L.map Generator.deg).sum ≤ r) :
    (L.map (generator A d)).prod ∈ yangianFiltration A d r :=
  Submodule.subset_span ⟨L, hL, rfl⟩

@[simp] theorem one_mem_yangianFiltration (r : ℕ) :
    (1 : Yangian A d) ∈ yangianFiltration A d r :=
  Submodule.subset_span ⟨[], by simp, by simp⟩

@[simp] theorem algebraMap_mem_yangianFiltration (c : ℂ) (r : ℕ) :
    algebraMap ℂ (Yangian A d) c ∈ yangianFiltration A d r := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c (one_mem_yangianFiltration r)

/-- A generator of degree at most `r` lies in `yangianFiltration A d r`. -/
theorem generator_mem_yangianFiltration {g : Generator ι} {r : ℕ} (hg : g.deg ≤ r) :
    generator A d g ∈ yangianFiltration A d r :=
  Submodule.subset_span ⟨[g], by simpa using hg, by simp⟩

/-- `xPos A d i s` lies in `yangianFiltration A d r` whenever `s ≤ r`. -/
theorem xPos_mem_yangianFiltration {i : ι} {s r : ℕ} (h : s ≤ r) :
    xPos A d i s ∈ yangianFiltration A d r := by
  rw [xPos_def]; exact generator_mem_yangianFiltration (g := .xPos i s) h

/-- `xNeg A d i s` lies in `yangianFiltration A d r` whenever `s ≤ r`. -/
theorem xNeg_mem_yangianFiltration {i : ι} {s r : ℕ} (h : s ≤ r) :
    xNeg A d i s ∈ yangianFiltration A d r := by
  rw [xNeg_def]; exact generator_mem_yangianFiltration (g := .xNeg i s) h

/-- `hGen A d i s` lies in `yangianFiltration A d r` whenever `s ≤ r`. -/
theorem hGen_mem_yangianFiltration {i : ι} {s r : ℕ} (h : s ≤ r) :
    hGen A d i s ∈ yangianFiltration A d r := by
  rw [hGen_def]; exact generator_mem_yangianFiltration (g := .hGen i s) h

/-- The degree filtration is monotone in the degree bound. -/
theorem yangianFiltration_mono {r s : ℕ} (h : r ≤ s) :
    yangianFiltration A d r ≤ yangianFiltration A d s :=
  Submodule.span_mono fun _ ⟨L, hL, hx⟩ ↦ ⟨L, hL.trans h, hx⟩

/-- `yangianFiltration A d` is monotone. -/
theorem monotone_yangianFiltration (A : Matrix ι ι ℤ) (d : ι → ℂ) :
    Monotone (yangianFiltration A d) := fun _ _ h ↦ yangianFiltration_mono h

/-- Multiplicativity of the degree filtration:
$Y(\mathfrak{g})_r \cdot Y(\mathfrak{g})_s \subseteq Y(\mathfrak{g})_{r + s}$. -/
theorem mul_mem_yangianFiltration {r s : ℕ} {x y : Yangian A d}
    (hx : x ∈ yangianFiltration A d r) (hy : y ∈ yangianFiltration A d s) :
    x * y ∈ yangianFiltration A d (r + s) := by
  refine Submodule.span_induction (p := fun a _ ↦ a * y ∈ yangianFiltration A d (r + s))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
    (fun c _ _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hx
  rintro _ ⟨L₁, hL₁, rfl⟩
  refine Submodule.span_induction
    (p := fun b _ ↦ (L₁.map (generator A d)).prod * b ∈ yangianFiltration A d (r + s))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv)
    (fun c _ _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hy
  rintro _ ⟨L₂, hL₂, rfl⟩
  exact Submodule.subset_span ⟨L₁ ++ L₂,
    by rw [List.map_append, List.sum_append]; exact Nat.add_le_add hL₁ hL₂,
    by rw [List.map_append, List.prod_append]⟩

/-- Commutators of elements of degrees at most `r` and `s` have degree at most `r + s`. -/
theorem comm_mem_yangianFiltration {r s : ℕ} {x y : Yangian A d}
    (hx : x ∈ yangianFiltration A d r) (hy : y ∈ yangianFiltration A d s) :
    x * y - y * x ∈ yangianFiltration A d (r + s) := by
  refine Submodule.sub_mem _ (mul_mem_yangianFiltration hx hy) ?_
  rw [add_comm]; exact mul_mem_yangianFiltration hy hx

/-- Every element of `Yangian A d` lies in some filtration piece `yangianFiltration A d r`. -/
theorem exists_mem_yangianFiltration (x : Yangian A d) : ∃ r, x ∈ yangianFiltration A d r := by
  induction x using Yangian.induction with
  | algebraMap c => exact ⟨0, algebraMap_mem_yangianFiltration c 0⟩
  | xPos _ r => exact ⟨r, xPos_mem_yangianFiltration le_rfl⟩
  | xNeg _ r => exact ⟨r, xNeg_mem_yangianFiltration le_rfl⟩
  | hGen _ r => exact ⟨r, hGen_mem_yangianFiltration le_rfl⟩
  | mul _ _ ha hb =>
    obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := hb
    exact ⟨r + s, mul_mem_yangianFiltration hr hs⟩
  | add _ _ ha hb =>
    obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := hb
    exact ⟨max r s, Submodule.add_mem _ (yangianFiltration_mono (le_max_left r s) hr)
      (yangianFiltration_mono (le_max_right r s) hs)⟩

/-- Exhaustiveness of the degree filtration: $\bigsqcup_{r \ge 0} Y(\mathfrak{g})_r = \top$. -/
theorem iSup_yangianFiltration (A : Matrix ι ι ℤ) (d : ι → ℂ) :
    ⨆ r, yangianFiltration A d r = ⊤ :=
  eq_top_iff.mpr fun x _ ↦
    let ⟨r, hr⟩ := exists_mem_yangianFiltration x
    Submodule.mem_iSup_of_mem r hr

/-- The degree-zero filtration piece equals the subalgebra generated by the degree-zero
generators `xPos A d i 0`, `xNeg A d i 0`, and `hGen A d i 0`. -/
theorem yangianFiltration_zero_eq_adjoin (A : Matrix ι ι ℤ) (d : ι → ℂ) :
    yangianFiltration A d 0 =
      (Algebra.adjoin ℂ {x : Yangian A d |
        ∃ i, x = xPos A d i 0 ∨ x = xNeg A d i 0 ∨ x = hGen A d i 0}).toSubmodule := by
  let S := Algebra.adjoin ℂ
    {x : Yangian A d | ∃ i, x = xPos A d i 0 ∨ x = xNeg A d i 0 ∨ x = hGen A d i 0}
  apply le_antisymm
  · rw [yangianFiltration_def, Submodule.span_le]
    rintro _ ⟨L, hL, rfl⟩; change (L.map (generator A d)).prod ∈ S
    induction L with
    | nil => exact S.one_mem
    | cons g rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.le_zero, Nat.add_eq_zero_iff] at hL
      rw [List.map_cons, List.prod_cons]
      refine S.mul_mem ?_ (ih (by omega))
      cases g with
      | xPos i r =>
        have hr : r = 0 := hL.1; subst hr
        exact Algebra.subset_adjoin ⟨i, Or.inl (xPos_def A d i 0).symm⟩
      | xNeg i r =>
        have hr : r = 0 := hL.1; subst hr
        exact Algebra.subset_adjoin ⟨i, Or.inr (Or.inl (xNeg_def A d i 0).symm)⟩
      | hGen i r =>
        have hr : r = 0 := hL.1; subst hr
        exact Algebra.subset_adjoin ⟨i, Or.inr (Or.inr (hGen_def A d i 0).symm)⟩
  · intro x hx; change x ∈ S at hx
    induction hx using Algebra.adjoin_induction with
    | mem _ hy =>
      obtain ⟨i, rfl | rfl | rfl⟩ := hy
      · exact xPos_mem_yangianFiltration le_rfl
      · exact xNeg_mem_yangianFiltration le_rfl
      · exact hGen_mem_yangianFiltration le_rfl
    | algebraMap c => exact algebraMap_mem_yangianFiltration c 0
    | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | mul _ _ _ _ ha hb => simpa using mul_mem_yangianFiltration ha hb

/-- Non-degeneracy witness on `YangianSl2`: `sl2E 1` is not in the degree-zero filtration piece. -/
theorem sl2E_one_notMem_yangianFiltration_zero :
    sl2E 1 ∉ yangianFiltration sl2Cartan sl2Symm 0 := by
  intro hmem
  rw [yangianFiltration_zero_eq_adjoin] at hmem
  have heval : ∀ x ∈ Algebra.adjoin ℂ {y : YangianSl2 |
      ∃ i, y = xPos sl2Cartan sl2Symm i 0 ∨ y = xNeg sl2Cartan sl2Symm i 0 ∨
        y = hGen sl2Cartan sl2Symm i 0}, evalMatSl2 0 x = evalMatSl2 1 x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem _ hy =>
      obtain ⟨i, rfl | rfl | rfl⟩ := hy <;> cases i
      · rw [← sl2E_def]; simp
      · rw [← sl2F_def]; simp
      · rw [← sl2H_def]; simp
    | algebraMap c => simp
    | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
    | mul _ _ _ _ ha hb => rw [map_mul, map_mul, ha, hb]
  have h01 := heval (sl2E 1) hmem
  simp only [evalMatSl2_sl2E, pow_one, zero_smul, one_smul] at h01
  have h10 := congr_fun (congr_fun h01 0) 1
  simp at h10

/-- The degree-zero filtration piece is strictly contained in the degree-one piece on
`YangianSl2`. -/
theorem yangianFiltration_sl2_zero_lt_one :
    yangianFiltration sl2Cartan sl2Symm 0 < yangianFiltration sl2Cartan sl2Symm 1 :=
  lt_of_le_of_ne (yangianFiltration_mono (by norm_num)) fun heq ↦
    sl2E_one_notMem_yangianFiltration_zero <| by
      rw [heq, sl2E_def]; exact xPos_mem_yangianFiltration le_rfl

end Filtration

section CommutatorShifts

variable {ι : Type*} {A : Matrix ι ι ℤ} {d : ι → ℂ}

private theorem anticomm_smul_mem {r s : ℕ} {x y : Yangian A d} (c : ℂ)
    (hx : x ∈ yangianFiltration A d r) (hy : y ∈ yangianFiltration A d s) :
    c • (x * y + y * x) ∈ yangianFiltration A d (r + s) :=
  Submodule.smul_mem _ c (Submodule.add_mem _ (mul_mem_yangianFiltration hx hy)
    (by rw [add_comm]; exact mul_mem_yangianFiltration hy hx))

/-- Raising commutator shift congruence from (Y5) modulo `yangianFiltration A d (r + s)`. -/
theorem xPos_comm_shift_mem_yangianFiltration (i j : ι) (r s : ℕ) :
    (xPos A d i (r + 1) * xPos A d j s - xPos A d j s * xPos A d i (r + 1)) -
      (xPos A d i r * xPos A d j (s + 1) - xPos A d j (s + 1) * xPos A d i r) ∈
      yangianFiltration A d (r + s) := by
  rw [xPos_succ_comm_xPos]
  exact anticomm_smul_mem _ (xPos_mem_yangianFiltration le_rfl) (xPos_mem_yangianFiltration le_rfl)

/-- Lowering commutator shift congruence from (Y5) modulo `yangianFiltration A d (r + s)`. -/
theorem xNeg_comm_shift_mem_yangianFiltration (i j : ι) (r s : ℕ) :
    (xNeg A d i (r + 1) * xNeg A d j s - xNeg A d j s * xNeg A d i (r + 1)) -
      (xNeg A d i r * xNeg A d j (s + 1) - xNeg A d j (s + 1) * xNeg A d i r) ∈
      yangianFiltration A d (r + s) := by
  rw [xNeg_succ_comm_xNeg]
  exact anticomm_smul_mem _ (xNeg_mem_yangianFiltration le_rfl) (xNeg_mem_yangianFiltration le_rfl)

/-- Cartan-raising commutator shift congruence from (Y3) modulo `yangianFiltration A d (r + s)`. -/
theorem hGen_xPos_comm_shift_mem_yangianFiltration (i j : ι) (r s : ℕ) :
    (hGen A d i (r + 1) * xPos A d j s - xPos A d j s * hGen A d i (r + 1)) -
      (hGen A d i r * xPos A d j (s + 1) - xPos A d j (s + 1) * hGen A d i r) ∈
      yangianFiltration A d (r + s) := by
  rw [hGen_succ_comm_xPos]
  exact anticomm_smul_mem _ (hGen_mem_yangianFiltration le_rfl) (xPos_mem_yangianFiltration le_rfl)

/-- Cartan-lowering commutator shift congruence from (Y3) modulo `yangianFiltration A d (r + s)`. -/
theorem hGen_xNeg_comm_shift_mem_yangianFiltration (i j : ι) (r s : ℕ) :
    (hGen A d i (r + 1) * xNeg A d j s - xNeg A d j s * hGen A d i (r + 1)) -
      (hGen A d i r * xNeg A d j (s + 1) - xNeg A d j (s + 1) * hGen A d i r) ∈
      yangianFiltration A d (r + s) := by
  rw [hGen_succ_comm_xNeg]
  exact anticomm_smul_mem _ (hGen_mem_yangianFiltration le_rfl) (xNeg_mem_yangianFiltration le_rfl)

private theorem shift_congr_of_step {M : Submodule ℂ (Yangian A d)} (f : ℕ → ℕ → Yangian A d)
    {r : ℕ} (hstep : ∀ a b, a + b = r → f (a + 1) b - f a (b + 1) ∈ M)
    {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ + r₂ = r + 1) (hs : s₁ + s₂ = r + 1) :
    f r₁ r₂ - f s₁ s₂ ∈ M := by
  have h0 : ∀ k m, k + m = r + 1 → f k m - f 0 (r + 1) ∈ M := by
    intro k; induction k with
    | zero => intro m hm; have hm' : m = r + 1 := (by omega); subst hm'; simp
    | succ k ih =>
      intro m hm
      have hsplit : f (k + 1) m - f 0 (r + 1) =
          (f (k + 1) m - f k (m + 1)) + (f k (m + 1) - f 0 (r + 1)) := by abel
      rw [hsplit]; exact M.add_mem (hstep k m (by omega)) (ih (m + 1) (by omega))
  have heq : f r₁ r₂ - f s₁ s₂ = (f r₁ r₂ - f 0 (r + 1)) - (f s₁ s₂ - f 0 (r + 1)) := by abel
  rw [heq]; exact M.sub_mem (h0 r₁ r₂ hr) (h0 s₁ s₂ hs)

/-- Any two decompositions `r₁ + r₂ = r + 1 = s₁ + s₂` yield congruent raising commutators modulo
`yangianFiltration A d r`. -/
theorem xPos_comm_sub_mem_yangianFiltration {i j : ι} {r₁ r₂ s₁ s₂ r : ℕ}
    (hr : r₁ + r₂ = r + 1) (hs : s₁ + s₂ = r + 1) :
    (xPos A d i r₁ * xPos A d j r₂ - xPos A d j r₂ * xPos A d i r₁) -
      (xPos A d i s₁ * xPos A d j s₂ - xPos A d j s₂ * xPos A d i s₁) ∈
      yangianFiltration A d r :=
  shift_congr_of_step (fun a b ↦ xPos A d i a * xPos A d j b - xPos A d j b * xPos A d i a)
    (fun a b hab ↦ hab ▸ xPos_comm_shift_mem_yangianFiltration i j a b) hr hs

/-- Any two decompositions `r₁ + r₂ = r + 1 = s₁ + s₂` yield congruent lowering commutators modulo
`yangianFiltration A d r`. -/
theorem xNeg_comm_sub_mem_yangianFiltration {i j : ι} {r₁ r₂ s₁ s₂ r : ℕ}
    (hr : r₁ + r₂ = r + 1) (hs : s₁ + s₂ = r + 1) :
    (xNeg A d i r₁ * xNeg A d j r₂ - xNeg A d j r₂ * xNeg A d i r₁) -
      (xNeg A d i s₁ * xNeg A d j s₂ - xNeg A d j s₂ * xNeg A d i s₁) ∈
      yangianFiltration A d r :=
  shift_congr_of_step (fun a b ↦ xNeg A d i a * xNeg A d j b - xNeg A d j b * xNeg A d i a)
    (fun a b hab ↦ hab ▸ xNeg_comm_shift_mem_yangianFiltration i j a b) hr hs

private theorem self_comm_mem_of_sub_mem {M : Submodule ℂ (Yangian A d)} {x y : Yangian A d}
    (h : (x * y - y * x) - (y * x - x * y) ∈ M) : x * y - y * x ∈ M := by
  have h2 : (x * y - y * x) - (y * x - x * y) = (2 : ℂ) • (x * y - y * x) := by
    rw [two_smul]; abel
  rw [h2] at h
  have hinv := M.smul_mem (2⁻¹ : ℂ) h
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at hinv

/-- Raising generators at the same vertex commute modulo lower filtration degree. -/
theorem xPos_self_comm_mem_yangianFiltration {i : ι} {r₁ r₂ r : ℕ} (hr : r₁ + r₂ = r + 1) :
    xPos A d i r₁ * xPos A d i r₂ - xPos A d i r₂ * xPos A d i r₁ ∈ yangianFiltration A d r :=
  self_comm_mem_of_sub_mem (xPos_comm_sub_mem_yangianFiltration hr (by omega))

/-- Lowering generators at the same vertex commute modulo lower filtration degree. -/
theorem xNeg_self_comm_mem_yangianFiltration {i : ι} {r₁ r₂ r : ℕ} (hr : r₁ + r₂ = r + 1) :
    xNeg A d i r₁ * xNeg A d i r₂ - xNeg A d i r₂ * xNeg A d i r₁ ∈ yangianFiltration A d r :=
  self_comm_mem_of_sub_mem (xNeg_comm_sub_mem_yangianFiltration hr (by omega))

/-- By Serre relation (Y6), raising generators at distinct vertices with `A i j = 0` commute. -/
theorem xPos_comm_xPos_of_cartan_zero {i j : ι} (hij : i ≠ j) (hA : A i j = 0) (r s : ℕ) :
    xPos A d i r * xPos A d j s - xPos A d j s * xPos A d i r = 0 := by
  have h := serre_xPos (A := A) (d := d) hij (fun _ ↦ r) s
  have h1 : (1 - A i j).toNat = 1 := by omega
  revert h; generalize (1 - A i j).toNat = n at h1; subst h1; intro h
  simpa [Fintype.sum_unique, List.ofFn_succ, nestedComm_cons, nestedComm_nil] using h

/-- By Serre relation (Y6), lowering generators at distinct vertices with `A i j = 0` commute. -/
theorem xNeg_comm_xNeg_of_cartan_zero {i j : ι} (hij : i ≠ j) (hA : A i j = 0) (r s : ℕ) :
    xNeg A d i r * xNeg A d j s - xNeg A d j s * xNeg A d i r = 0 := by
  have h := serre_xNeg (A := A) (d := d) hij (fun _ ↦ r) s
  have h1 : (1 - A i j).toNat = 1 := by omega
  revert h; generalize (1 - A i j).toNat = n at h1; subst h1; intro h
  simpa [Fintype.sum_unique, List.ofFn_succ, nestedComm_cons, nestedComm_nil] using h

end CommutatorShifts

section RootBrackets

variable {ι : Type*} {A : Matrix ι ι ℤ} {d : ι → ℂ}

/-- Iterated raising root-vector bracket
`[X⁺_{i₁, r₁}, [X⁺_{i₂, r₂}, …, [X⁺_{i_{p-1}, r_{p-1}}, X⁺_{i_p, r_p}] … ]]`, sending `[]` to `0`.
-/
def rootBracketPos (A : Matrix ι ι ℤ) (d : ι → ℂ) : List (ι × ℕ) → Yangian A d
  | [] => 0
  | [(i, r)] => xPos A d i r
  | (i, r) :: p :: rest =>
      xPos A d i r * rootBracketPos A d (p :: rest) -
        rootBracketPos A d (p :: rest) * xPos A d i r

/-- Iterated lowering root-vector bracket
`[X⁻_{i₁, r₁}, [X⁻_{i₂, r₂}, …, [X⁻_{i_{p-1}, r_{p-1}}, X⁻_{i_p, r_p}] … ]]`, sending `[]` to `0`.
-/
def rootBracketNeg (A : Matrix ι ι ℤ) (d : ι → ℂ) : List (ι × ℕ) → Yangian A d
  | [] => 0
  | [(i, r)] => xNeg A d i r
  | (i, r) :: p :: rest =>
      xNeg A d i r * rootBracketNeg A d (p :: rest) -
        rootBracketNeg A d (p :: rest) * xNeg A d i r

/-- Cartan root-vector element $H_{\alpha, r} = [X^+_{\alpha, 0}, X^-_{\alpha, r}]$ attached to
a list `L` of vertex-degree pairs. -/
def rootBracketH (A : Matrix ι ι ℤ) (d : ι → ℂ) (L : List (ι × ℕ)) : Yangian A d :=
  let L0 := L.map fun p ↦ (p.1, 0)
  rootBracketPos A d L0 * rootBracketNeg A d L - rootBracketNeg A d L * rootBracketPos A d L0

@[simp] theorem rootBracketPos_nil : rootBracketPos A d [] = 0 := by rfl

@[simp] theorem rootBracketPos_singleton (i : ι) (r : ℕ) :
    rootBracketPos A d [(i, r)] = xPos A d i r := by rfl

@[simp] theorem rootBracketPos_cons_cons (i : ι) (r : ℕ) (p : ι × ℕ) (rest : List (ι × ℕ)) :
    rootBracketPos A d ((i, r) :: p :: rest) =
      xPos A d i r * rootBracketPos A d (p :: rest) -
        rootBracketPos A d (p :: rest) * xPos A d i r := by rfl

@[simp] theorem rootBracketNeg_nil : rootBracketNeg A d [] = 0 := by rfl

@[simp] theorem rootBracketNeg_singleton (i : ι) (r : ℕ) :
    rootBracketNeg A d [(i, r)] = xNeg A d i r := by rfl

@[simp] theorem rootBracketNeg_cons_cons (i : ι) (r : ℕ) (p : ι × ℕ) (rest : List (ι × ℕ)) :
    rootBracketNeg A d ((i, r) :: p :: rest) =
      xNeg A d i r * rootBracketNeg A d (p :: rest) -
        rootBracketNeg A d (p :: rest) * xNeg A d i r := by rfl

theorem rootBracketH_def (L : List (ι × ℕ)) :
    rootBracketH A d L =
      rootBracketPos A d (L.map fun p ↦ (p.1, 0)) * rootBracketNeg A d L -
        rootBracketNeg A d L * rootBracketPos A d (L.map fun p ↦ (p.1, 0)) := by rfl

@[simp] theorem rootBracketH_nil : rootBracketH A d [] = 0 := by simp [rootBracketH_def]

/-- For a simple root, `rootBracketH A d [(i, r)]` recovers `hGen A d i r` by relation (Y4). -/
@[simp] theorem rootBracketH_singleton (i : ι) (r : ℕ) :
    rootBracketH A d [(i, r)] = hGen A d i r := by
  simp [rootBracketH_def, xPos_comm_xNeg_same]

private def rootBracketGen (gen : ι → ℕ → Yangian A d) : List (ι × ℕ) → Yangian A d
  | [] => 0
  | [(i, r)] => gen i r
  | (i, r) :: p :: rest =>
      gen i r * rootBracketGen gen (p :: rest) - rootBracketGen gen (p :: rest) * gen i r

private theorem rootBracketPos_eq_gen : ∀ L, rootBracketPos A d L = rootBracketGen (xPos A d) L
  | [] => rfl
  | [(_, _)] => rfl
  | (_, _) :: p :: rest => by
    simp only [rootBracketPos_cons_cons, rootBracketGen, rootBracketPos_eq_gen (p :: rest)]

private theorem rootBracketNeg_eq_gen : ∀ L, rootBracketNeg A d L = rootBracketGen (xNeg A d) L
  | [] => rfl
  | [(_, _)] => rfl
  | (_, _) :: p :: rest => by
    simp only [rootBracketNeg_cons_cons, rootBracketGen, rootBracketNeg_eq_gen (p :: rest)]

private theorem rootBracketGen_mem_yangianFiltration {gen : ι → ℕ → Yangian A d}
    (hmem : ∀ i r, gen i r ∈ yangianFiltration A d r) :
    ∀ L, rootBracketGen gen L ∈ yangianFiltration A d (L.map Prod.snd).sum
  | [] => Submodule.zero_mem _
  | [(i, r)] => by simpa [rootBracketGen] using hmem i r
  | (i, r) :: p :: rest => by
    simpa only [rootBracketGen, List.map_cons, List.sum_cons] using
      comm_mem_yangianFiltration (hmem i r) (rootBracketGen_mem_yangianFiltration hmem (p :: rest))

/-- An iterated raising root-vector bracket lies in the filtration piece of its total degree. -/
theorem rootBracketPos_mem_yangianFiltration (L : List (ι × ℕ)) :
    rootBracketPos A d L ∈ yangianFiltration A d (L.map Prod.snd).sum :=
  rootBracketPos_eq_gen L ▸
    rootBracketGen_mem_yangianFiltration (fun _ _ ↦ xPos_mem_yangianFiltration le_rfl) L

/-- An iterated lowering root-vector bracket lies in the filtration piece of its total degree. -/
theorem rootBracketNeg_mem_yangianFiltration (L : List (ι × ℕ)) :
    rootBracketNeg A d L ∈ yangianFiltration A d (L.map Prod.snd).sum :=
  rootBracketNeg_eq_gen L ▸
    rootBracketGen_mem_yangianFiltration (fun _ _ ↦ xNeg_mem_yangianFiltration le_rfl) L

private theorem sum_snd_map_zero :
    ∀ L : List (ι × ℕ), ((L.map fun p ↦ (p.1, 0)).map Prod.snd).sum = 0
  | [] => rfl
  | _ :: rest => by simp only [List.map_cons, List.sum_cons, zero_add]; exact sum_snd_map_zero rest

/-- A Cartan root-vector element `rootBracketH A d L` lies in the filtration piece of the total
degree of `L`. -/
theorem rootBracketH_mem_yangianFiltration (L : List (ι × ℕ)) :
    rootBracketH A d L ∈ yangianFiltration A d (L.map Prod.snd).sum := by
  rw [rootBracketH_def]
  have hpos : rootBracketPos A d (L.map fun p ↦ (p.1, 0)) ∈ yangianFiltration A d 0 := by
    have h := rootBracketPos_mem_yangianFiltration (A := A) (d := d) (L.map fun p ↦ (p.1, 0))
    rwa [sum_snd_map_zero] at h
  simpa using comm_mem_yangianFiltration hpos (rootBracketNeg_mem_yangianFiltration L)

end RootBrackets

section DecompositionIndependence

variable {ι : Type*} {A : Matrix ι ι ℤ} {d : ι → ℂ}

private abbrev br (x y : Yangian A d) : Yangian A d := x * y - y * x

private theorem jacobi_br (x y z : Yangian A d) :
    br x (br y z) = br (br x y) z + br y (br x z) := by simp only [br]; noncomm_ring

private theorem map_zero_of_sum_snd_eq_zero :
    ∀ L : List (ι × ℕ), (L.map Prod.snd).sum = 0 → L.map (fun p ↦ (p.1, 0)) = L
  | [], _ => rfl
  | (i, a) :: rest, h => by
    simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at h
    rcases h with ⟨rfl, hrest⟩; simp [map_zero_of_sum_snd_eq_zero rest hrest]

private theorem comm_gen_comm_mem {gen : ι → ℕ → Yangian A d}
    (hshift : ∀ i j a b,
      br (gen i (a + 1)) (gen j b) - br (gen i a) (gen j (b + 1)) ∈ yangianFiltration A d (a + b))
    (hzero : ∀ {i j}, i ≠ j → A i j = 0 → ∀ a b, br (gen i a) (gen j b) = 0)
    {i j : ι} (hij : i = j ∨ A i j = 0) (p q : ℕ) {t M : ℕ} (hM : p + q + t ≤ M + 1)
    {z : Yangian A d} (hz : z ∈ yangianFiltration A d t) :
    br z (br (gen i p) (gen j q)) ∈ yangianFiltration A d M := by
  classical
  by_cases heq : i = j
  · subst heq
    cases h : p + q with
    | zero =>
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst hp; subst hq; simp [br]
    | succ m =>
      have hself : br (gen i p) (gen i q) ∈ yangianFiltration A d m :=
        self_comm_mem_of_sub_mem <| shift_congr_of_step (fun a b ↦ br (gen i a) (gen i b))
          (fun a b hab ↦ hab ▸ hshift i i a b) h (by omega)
      exact yangianFiltration_mono (by omega : t + m ≤ M) (comm_mem_yangianFiltration hz hself)
  · rw [hzero heq (hij.resolve_left heq) p q]; simp [br]

private theorem rootBracketGen_comm_of_forall_zero {gen : ι → ℕ → Yangian A d}
    (hzero : ∀ {i j}, i ≠ j → A i j = 0 → ∀ a b, br (gen i a) (gen j b) = 0)
    {i : ι} (a : ℕ) : ∀ {L : List (ι × ℕ)}, (∀ p ∈ L, i ≠ p.1 ∧ A i p.1 = 0) →
      br (gen i a) (rootBracketGen gen L) = 0
  | [], _ => by simp [rootBracketGen, br]
  | [(j, b)], hL => let hp := hL (j, b) (by simp); hzero hp.1 hp.2 a b
  | (j, b) :: q :: qs, hL => by
    have hp := hL (j, b) (by simp)
    have hrest := rootBracketGen_comm_of_forall_zero hzero a (L := q :: qs)
      fun u hu ↦ hL u (List.mem_cons_of_mem _ hu)
    change br (gen i a) (br (gen j b) (rootBracketGen gen (q :: qs))) = 0
    rw [jacobi_br, hzero hp.1 hp.2 a b, hrest]; simp [br]

private theorem rootBracketGen_concentrateHead {gen : ι → ℕ → Yangian A d}
    (hmem : ∀ i r, gen i r ∈ yangianFiltration A d r)
    (hshift : ∀ i j a b,
      br (gen i (a + 1)) (gen j b) - br (gen i a) (gen j (b + 1)) ∈ yangianFiltration A d (a + b))
    (hzero : ∀ {i j}, i ≠ j → A i j = 0 → ∀ a b, br (gen i a) (gen j b) = 0) :
    ∀ (L : List (ι × ℕ)) (r : ℕ), (L.map Prod.snd).sum = r + 1 →
      (∀ a b (ha : a < L.length) (hb : b < L.length),
        a + 2 ≤ b → L[a].1 ≠ L[b].1 ∧ A L[a].1 L[b].1 = 0) →
      match L with
      | [] => True
      | (i, _) :: rest => rootBracketGen gen L -
          rootBracketGen gen ((i, r + 1) :: rest.map fun p ↦ (p.1, 0)) ∈ yangianFiltration A d r
  | [], _, _, _ => trivial
  | [(i, a)], r, hsum, _ => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    subst hsum; simp
  | (i, a) :: (j, b) :: tail, r, hsum, hnonadj => by
    dsimp only
    set d_rest := (((j, b) :: tail).map Prod.snd).sum with hd_rest
    have ha_rest : a + d_rest = r + 1 := by simpa [hd_rest] using hsum
    cases hd : d_rest with
    | zero =>
      have ha : a = r + 1 := by omega
      subst ha; rw [map_zero_of_sum_snd_eq_zero ((j, b) :: tail) hd, sub_self]
      exact Submodule.zero_mem _
    | succ m =>
      have hih := rootBracketGen_concentrateHead hmem hshift hzero ((j, b) :: tail) m hd
        fun x y hx hy hxy ↦ hnonadj (x + 1) (y + 1) (by simpa using Nat.succ_lt_succ hx)
          (by simpa using Nat.succ_lt_succ hy) (by omega)
      dsimp only at hih
      set tail0 := tail.map fun u ↦ (u.1, 0)
      have hstep1 : rootBracketGen gen ((i, a) :: (j, b) :: tail) -
          rootBracketGen gen ((i, a) :: (j, m + 1) :: tail0) ∈ yangianFiltration A d r := by
        have hrew : rootBracketGen gen ((i, a) :: (j, b) :: tail) -
            rootBracketGen gen ((i, a) :: (j, m + 1) :: tail0) =
            br (gen i a) (rootBracketGen gen ((j, b) :: tail) -
              rootBracketGen gen ((j, m + 1) :: tail0)) := by
          simp only [rootBracketGen, br]; noncomm_ring
        rw [hrew]; exact yangianFiltration_mono (by omega : a + m ≤ r)
          (comm_mem_yangianFiltration (hmem i a) hih)
      have hstep2 : rootBracketGen gen ((i, a) :: (j, m + 1) :: tail0) -
          rootBracketGen gen ((i, r + 1) :: (j, 0) :: tail0) ∈ yangianFiltration A d r := by
        have hpair := shift_congr_of_step (fun u v ↦ br (gen i u) (gen j v))
          (fun u v huv ↦ huv ▸ hshift i j u v) (by omega : a + (m + 1) = r + 1)
          (by omega : (r + 1) + 0 = r + 1)
        cases htail0 : tail0 with
        | nil => simpa [rootBracketGen, br] using hpair
        | cons w ws =>
          have hdisj : ∀ u ∈ w :: ws, i ≠ u.1 ∧ A i u.1 = 0 := by
            intro u hu; rw [← htail0] at hu
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
            exact hnonadj 0 (k + 2) (by simp) (by simpa using Nat.add_lt_add_right hk 2) (by omega)
          have hZ0 : rootBracketGen gen (w :: ws) ∈ yangianFiltration A d 0 := by
            have hsum0 : ((w :: ws).map Prod.snd).sum = 0 := by
              rw [← htail0]; exact sum_snd_map_zero tail
            have hz := rootBracketGen_mem_yangianFiltration hmem (w :: ws); rwa [hsum0] at hz
          have hZ_comm : ∀ s, br (gen i s) (rootBracketGen gen (w :: ws)) = 0 :=
            fun s ↦ rootBracketGen_comm_of_forall_zero hzero s hdisj
          have hrew : rootBracketGen gen ((i, a) :: (j, m + 1) :: w :: ws) -
              rootBracketGen gen ((i, r + 1) :: (j, 0) :: w :: ws) =
              br (br (gen i a) (gen j (m + 1)) - br (gen i (r + 1)) (gen j 0))
                (rootBracketGen gen (w :: ws)) := by
            change br (gen i a) (br (gen j (m + 1)) (rootBracketGen gen (w :: ws))) -
              br (gen i (r + 1)) (br (gen j 0) (rootBracketGen gen (w :: ws))) = _
            rw [jacobi_br (gen i a), jacobi_br (gen i (r + 1)), hZ_comm a, hZ_comm (r + 1)]
            simp only [br]; noncomm_ring
          rw [hrew]; simpa using comm_mem_yangianFiltration hpair hZ0
      have htot : rootBracketGen gen ((i, a) :: (j, b) :: tail) -
          rootBracketGen gen ((i, r + 1) :: (j, 0) :: tail0) =
          (rootBracketGen gen ((i, a) :: (j, b) :: tail) -
            rootBracketGen gen ((i, a) :: (j, m + 1) :: tail0)) +
          (rootBracketGen gen ((i, a) :: (j, m + 1) :: tail0) -
            rootBracketGen gen ((i, r + 1) :: (j, 0) :: tail0)) := by abel
      simpa [tail0] using htot ▸ Submodule.add_mem _ hstep1 hstep2

private theorem rootBracketGen_sub_mem_of_nonadj_zero {gen : ι → ℕ → Yangian A d}
    (hmem : ∀ i r, gen i r ∈ yangianFiltration A d r)
    (hshift : ∀ i j a b,
      br (gen i (a + 1)) (gen j b) - br (gen i a) (gen j (b + 1)) ∈ yangianFiltration A d (a + b))
    (hzero : ∀ {i j}, i ≠ j → A i j = 0 → ∀ a b, br (gen i a) (gen j b) = 0)
    {L₁ L₂ : List (ι × ℕ)} {r : ℕ} (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r + 1) (hsum₂ : (L₂.map Prod.snd).sum = r + 1)
    (hnonadj : ∀ a b (ha : a < L₁.length) (hb : b < L₁.length),
      a + 2 ≤ b → L₁[a].1 ≠ L₁[b].1 ∧ A L₁[a].1 L₁[b].1 = 0) :
    rootBracketGen gen L₁ - rootBracketGen gen L₂ ∈ yangianFiltration A d r := by
  have hlen : L₁.length = L₂.length := by simpa using congr_arg List.length hfst
  have hfst_get : ∀ k (hk₁ : k < L₁.length) (hk₂ : k < L₂.length), L₁[k].1 = L₂[k].1 :=
    fun k hk₁ hk₂ ↦ by
      simpa [List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂] using
        congr_arg (fun l ↦ l[k]?) hfst
  have hnonadj₂ : ∀ a b (ha : a < L₂.length) (hb : b < L₂.length),
      a + 2 ≤ b → L₂[a].1 ≠ L₂[b].1 ∧ A L₂[a].1 L₂[b].1 = 0 := fun a b ha hb hab ↦ by
    rw [← hfst_get a (hlen ▸ ha) ha, ← hfst_get b (hlen ▸ hb) hb]
    exact hnonadj a b (hlen ▸ ha) (hlen ▸ hb) hab
  cases L₁ with
  | nil => simp at hsum₁
  | cons p₁ rest₁ =>
    cases L₂ with
    | nil => simp at hsum₂
    | cons p₂ rest₂ =>
      rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
      simp only [List.map_cons, List.cons.injEq] at hfst; rcases hfst with ⟨rfl, hrest_fst⟩
      have h1 := rootBracketGen_concentrateHead hmem hshift hzero ((i₁, a₁) :: rest₁) r hsum₁
        hnonadj
      have h2 := rootBracketGen_concentrateHead hmem hshift hzero ((i₁, a₂) :: rest₂) r hsum₂
        hnonadj₂
      dsimp only at h1 h2
      have hmap_eq : rest₁.map (fun p ↦ (p.1, 0)) = rest₂.map (fun p ↦ (p.1, 0)) := by
        calc rest₁.map (fun p ↦ (p.1, 0))
            = (rest₁.map Prod.fst).map (fun k ↦ (k, 0)) := by simp [List.map_map]
          _ = (rest₂.map Prod.fst).map (fun k ↦ (k, 0)) := by rw [hrest_fst]
          _ = rest₂.map (fun p ↦ (p.1, 0)) := by simp [List.map_map]
      rw [hmap_eq] at h1
      have hsub : rootBracketGen gen ((i₁, a₁) :: rest₁) - rootBracketGen gen ((i₁, a₂) :: rest₂) =
          (rootBracketGen gen ((i₁, a₁) :: rest₁) -
            rootBracketGen gen ((i₁, r + 1) :: rest₂.map fun p ↦ (p.1, 0))) -
          (rootBracketGen gen ((i₁, a₂) :: rest₂) -
            rootBracketGen gen ((i₁, r + 1) :: rest₂.map fun p ↦ (p.1, 0))) := by abel
      rw [hsub]; exact Submodule.sub_mem _ h1 h2

private theorem rootBracketGen_triple_step {gen : ι → ℕ → Yangian A d}
    (hmem : ∀ i r, gen i r ∈ yangianFiltration A d r)
    (hshift : ∀ i j a b,
      br (gen i (a + 1)) (gen j b) - br (gen i a) (gen j (b + 1)) ∈ yangianFiltration A d (a + b))
    (hzero : ∀ {i j}, i ≠ j → A i j = 0 → ∀ a b, br (gen i a) (gen j b) = 0)
    {i j k : ι} (htri : i = j ∨ j = k ∨ i = k ∨ A i j = 0 ∨ A i k = 0 ∨ A j k = 0) (p q : ℕ) :
    br (gen i (p + 1)) (br (gen j q) (gen k 0)) - br (gen i p) (br (gen j (q + 1)) (gen k 0)) ∈
      yangianFiltration A d (p + q) := by
  have hij_case (hij : i = j ∨ A i j = 0) :
      br (gen i (p + 1)) (br (gen j q) (gen k 0)) - br (gen i p) (br (gen j (q + 1)) (gen k 0)) ∈
        yangianFiltration A d (p + q) := by
    have h1 := Submodule.neg_mem _
      (comm_gen_comm_mem hshift hzero hij (p + 1) q (M := p + q) (by omega) (hmem k 0))
    have h2 := yangianFiltration_mono (by omega : q + (p + 0) ≤ p + q)
      (comm_mem_yangianFiltration (hmem j q) (hshift i k p 0))
    have h3 := comm_gen_comm_mem hshift hzero hij p q (M := p + q) (by omega) (hmem k 1)
    have h4 := Submodule.neg_mem _ (yangianFiltration_mono (by omega : p + (q + 0) ≤ p + q)
      (comm_mem_yangianFiltration (hmem i p) (hshift j k q 0)))
    have hsum : br (gen i (p + 1)) (br (gen j q) (gen k 0)) -
        br (gen i p) (br (gen j (q + 1)) (gen k 0)) =
        (-br (gen k 0) (br (gen i (p + 1)) (gen j q))) +
        br (gen j q) (br (gen i (p + 1)) (gen k 0) - br (gen i p) (gen k 1)) +
        br (gen k 1) (br (gen i p) (gen j q)) +
        (-br (gen i p) (br (gen j (q + 1)) (gen k 0) - br (gen j q) (gen k 1))) := by
      simp only [br]; noncomm_ring
    rw [hsum]; exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3) h4
  have hik_case (hik : i = k ∨ A i k = 0) :
      br (gen i (p + 1)) (br (gen j q) (gen k 0)) - br (gen i p) (br (gen j (q + 1)) (gen k 0)) ∈
        yangianFiltration A d (p + q) := by
    have h1 := comm_gen_comm_mem hshift hzero hik (p + 1) 0 (M := p + q) (by omega) (hmem j q)
    have h2 : br (br (gen i (p + 1)) (gen j q) - br (gen i p) (gen j (q + 1))) (gen k 0) ∈
        yangianFiltration A d (p + q) := by
      simpa using comm_mem_yangianFiltration (hshift i j p q) (hmem k 0)
    have h3 := comm_gen_comm_mem hshift hzero hik p 0 (M := p + q) (by omega) (hmem j (q + 1))
    have hsum : br (gen i (p + 1)) (br (gen j q) (gen k 0)) -
        br (gen i p) (br (gen j (q + 1)) (gen k 0)) =
        br (br (gen i (p + 1)) (gen j q) - br (gen i p) (gen j (q + 1))) (gen k 0) +
        br (gen j q) (br (gen i (p + 1)) (gen k 0)) -
        br (gen j (q + 1)) (br (gen i p) (gen k 0)) := by simp only [br]; noncomm_ring
    rw [hsum]; exact Submodule.sub_mem _ (Submodule.add_mem _ h2 h1) h3
  have hjk_case (hjk : j = k ∨ A j k = 0) := Submodule.sub_mem _
    (comm_gen_comm_mem hshift hzero hjk q 0 (M := p + q) (by omega) (hmem i (p + 1)))
    (comm_gen_comm_mem hshift hzero hjk (q + 1) 0 (M := p + q) (by omega) (hmem i p))
  rcases htri with h | h | h | h | h | h
  · exact hij_case (Or.inl h)
  · exact hjk_case (Or.inl h)
  · exact hik_case (Or.inl h)
  · exact hij_case (Or.inr h)
  · exact hik_case (Or.inr h)
  · exact hjk_case (Or.inr h)

private theorem rootBracketGen_triple_sub_mem {gen : ι → ℕ → Yangian A d}
    (hmem : ∀ i r, gen i r ∈ yangianFiltration A d r)
    (hshift : ∀ i j a b,
      br (gen i (a + 1)) (gen j b) - br (gen i a) (gen j (b + 1)) ∈ yangianFiltration A d (a + b))
    (hzero : ∀ {i j}, i ≠ j → A i j = 0 → ∀ a b, br (gen i a) (gen j b) = 0)
    {i j k : ι} (htri : i = j ∨ j = k ∨ i = k ∨ A i j = 0 ∨ A i k = 0 ∨ A j k = 0)
    {a₁ b₁ c₁ a₂ b₂ c₂ r : ℕ} (h₁ : a₁ + b₁ + c₁ = r + 1) (h₂ : a₂ + b₂ + c₂ = r + 1) :
    rootBracketGen gen [(i, a₁), (j, b₁), (k, c₁)] -
      rootBracketGen gen [(i, a₂), (j, b₂), (k, c₂)] ∈ yangianFiltration A d r := by
  have hconc : ∀ a b c, a + b + c = r + 1 →
      rootBracketGen gen [(i, a), (j, b), (k, c)] -
        rootBracketGen gen [(i, r + 1), (j, 0), (k, 0)] ∈ yangianFiltration A d r := by
    intro a b c hsum
    cases hbc : b + c with
    | zero =>
      have : a = r + 1 := by omega
      have : b = 0 := by omega
      have : c = 0 := by omega
      subst_vars; simp
    | succ m =>
      have hpair := shift_congr_of_step (fun u v ↦ br (gen j u) (gen k v))
        (fun u v huv ↦ huv ▸ hshift j k u v) hbc (by omega : (m + 1) + 0 = m + 1)
      have hstep1 : rootBracketGen gen [(i, a), (j, b), (k, c)] -
          rootBracketGen gen [(i, a), (j, m + 1), (k, 0)] ∈ yangianFiltration A d r := by
        have heq : rootBracketGen gen [(i, a), (j, b), (k, c)] -
            rootBracketGen gen [(i, a), (j, m + 1), (k, 0)] =
            br (gen i a) (br (gen j b) (gen k c) - br (gen j (m + 1)) (gen k 0)) := by
          simp only [rootBracketGen, br]; noncomm_ring
        rw [heq]; exact yangianFiltration_mono (by omega : a + m ≤ r)
          (comm_mem_yangianFiltration (hmem i a) hpair)
      have hstep2 : rootBracketGen gen [(i, a), (j, m + 1), (k, 0)] -
          rootBracketGen gen [(i, r + 1), (j, 0), (k, 0)] ∈ yangianFiltration A d r :=
        shift_congr_of_step (fun p q ↦ br (gen i p) (br (gen j q) (gen k 0)))
          (fun p q hpq ↦ hpq ▸ rootBracketGen_triple_step hmem hshift hzero htri p q)
          (by omega : a + (m + 1) = r + 1) (by omega : (r + 1) + 0 = r + 1)
      have htot : rootBracketGen gen [(i, a), (j, b), (k, c)] -
          rootBracketGen gen [(i, r + 1), (j, 0), (k, 0)] =
          (rootBracketGen gen [(i, a), (j, b), (k, c)] -
            rootBracketGen gen [(i, a), (j, m + 1), (k, 0)]) +
          (rootBracketGen gen [(i, a), (j, m + 1), (k, 0)] -
            rootBracketGen gen [(i, r + 1), (j, 0), (k, 0)]) := by abel
      rw [htot]; exact Submodule.add_mem _ hstep1 hstep2
  have hsub : rootBracketGen gen [(i, a₁), (j, b₁), (k, c₁)] -
      rootBracketGen gen [(i, a₂), (j, b₂), (k, c₂)] =
      (rootBracketGen gen [(i, a₁), (j, b₁), (k, c₁)] -
        rootBracketGen gen [(i, r + 1), (j, 0), (k, 0)]) -
      (rootBracketGen gen [(i, a₂), (j, b₂), (k, c₂)] -
        rootBracketGen gen [(i, r + 1), (j, 0), (k, 0)]) := by abel
  rw [hsub]; exact Submodule.sub_mem _ (hconc a₁ b₁ c₁ h₁) (hconc a₂ b₂ c₂ h₂)

/-- Congruence of `rootBracketH` follows from congruence of `rootBracketNeg`. -/
theorem rootBracketH_sub_mem_of_rootBracketNeg {L₁ L₂ : List (ι × ℕ)} {r : ℕ}
    (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hneg : rootBracketNeg A d L₁ - rootBracketNeg A d L₂ ∈ yangianFiltration A d r) :
    rootBracketH A d L₁ - rootBracketH A d L₂ ∈ yangianFiltration A d r := by
  have h0eq : L₁.map (fun p ↦ (p.1, 0)) = L₂.map (fun p ↦ (p.1, 0)) := by
    calc L₁.map (fun p ↦ (p.1, 0))
        = (L₁.map Prod.fst).map (fun k ↦ (k, 0)) := by simp [List.map_map]
      _ = (L₂.map Prod.fst).map (fun k ↦ (k, 0)) := by rw [hfst]
      _ = L₂.map (fun p ↦ (p.1, 0)) := by simp [List.map_map]
  have hpos0 : rootBracketPos A d (L₁.map fun p ↦ (p.1, 0)) ∈ yangianFiltration A d 0 := by
    have h := rootBracketPos_mem_yangianFiltration (A := A) (d := d) (L₁.map fun p ↦ (p.1, 0))
    rwa [sum_snd_map_zero] at h
  have hrew : rootBracketH A d L₁ - rootBracketH A d L₂ =
      br (rootBracketPos A d (L₁.map fun p ↦ (p.1, 0)))
        (rootBracketNeg A d L₁ - rootBracketNeg A d L₂) := by
    rw [rootBracketH_def, rootBracketH_def, ← h0eq]; simp only [br]; noncomm_ring
  rw [hrew]; simpa using comm_mem_yangianFiltration hpos0 hneg

/-- Decomposition independence modulo lower filtration degree for raising brackets along any
sequence whose nonadjacent vertices are distinct with zero Cartan entry. -/
theorem rootBracketPos_sub_mem_of_nonadj_zero {L₁ L₂ : List (ι × ℕ)} {r : ℕ}
    (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r + 1) (hsum₂ : (L₂.map Prod.snd).sum = r + 1)
    (hnonadj : ∀ a b (ha : a < L₁.length) (hb : b < L₁.length),
      a + 2 ≤ b → L₁[a].1 ≠ L₁[b].1 ∧ A L₁[a].1 L₁[b].1 = 0) :
    rootBracketPos A d L₁ - rootBracketPos A d L₂ ∈ yangianFiltration A d r := by
  rw [rootBracketPos_eq_gen, rootBracketPos_eq_gen]
  exact rootBracketGen_sub_mem_of_nonadj_zero (fun _ _ ↦ xPos_mem_yangianFiltration le_rfl)
    xPos_comm_shift_mem_yangianFiltration xPos_comm_xPos_of_cartan_zero hfst hsum₁ hsum₂ hnonadj

/-- Decomposition independence modulo lower filtration degree for lowering brackets along any
sequence whose nonadjacent vertices are distinct with zero Cartan entry. -/
theorem rootBracketNeg_sub_mem_of_nonadj_zero {L₁ L₂ : List (ι × ℕ)} {r : ℕ}
    (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r + 1) (hsum₂ : (L₂.map Prod.snd).sum = r + 1)
    (hnonadj : ∀ a b (ha : a < L₁.length) (hb : b < L₁.length),
      a + 2 ≤ b → L₁[a].1 ≠ L₁[b].1 ∧ A L₁[a].1 L₁[b].1 = 0) :
    rootBracketNeg A d L₁ - rootBracketNeg A d L₂ ∈ yangianFiltration A d r := by
  rw [rootBracketNeg_eq_gen, rootBracketNeg_eq_gen]
  exact rootBracketGen_sub_mem_of_nonadj_zero (fun _ _ ↦ xNeg_mem_yangianFiltration le_rfl)
    xNeg_comm_shift_mem_yangianFiltration xNeg_comm_xNeg_of_cartan_zero hfst hsum₁ hsum₂ hnonadj

/-- Decomposition independence modulo lower filtration degree for Cartan root-vector elements along
any sequence whose nonadjacent vertices are distinct with zero Cartan entry. -/
theorem rootBracketH_sub_mem_of_nonadj_zero {L₁ L₂ : List (ι × ℕ)} {r : ℕ}
    (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r + 1) (hsum₂ : (L₂.map Prod.snd).sum = r + 1)
    (hnonadj : ∀ a b (ha : a < L₁.length) (hb : b < L₁.length),
      a + 2 ≤ b → L₁[a].1 ≠ L₁[b].1 ∧ A L₁[a].1 L₁[b].1 = 0) :
    rootBracketH A d L₁ - rootBracketH A d L₂ ∈ yangianFiltration A d r :=
  rootBracketH_sub_mem_of_rootBracketNeg hfst
    (rootBracketNeg_sub_mem_of_nonadj_zero hfst hsum₁ hsum₂ hnonadj)

/-- Unconditional decomposition independence for raising brackets of length at most `2`. -/
theorem rootBracketPos_sub_mem_of_length_le_two {L₁ L₂ : List (ι × ℕ)} {r : ℕ}
    (hlen : L₁.length ≤ 2) (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r + 1) (hsum₂ : (L₂.map Prod.snd).sum = r + 1) :
    rootBracketPos A d L₁ - rootBracketPos A d L₂ ∈ yangianFiltration A d r :=
  rootBracketPos_sub_mem_of_nonadj_zero hfst hsum₁ hsum₂ (fun _ _ _ hb hab ↦ by omega)

/-- Unconditional decomposition independence for lowering brackets of length at most `2`. -/
theorem rootBracketNeg_sub_mem_of_length_le_two {L₁ L₂ : List (ι × ℕ)} {r : ℕ}
    (hlen : L₁.length ≤ 2) (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r + 1) (hsum₂ : (L₂.map Prod.snd).sum = r + 1) :
    rootBracketNeg A d L₁ - rootBracketNeg A d L₂ ∈ yangianFiltration A d r :=
  rootBracketNeg_sub_mem_of_nonadj_zero hfst hsum₁ hsum₂ (fun _ _ _ hb hab ↦ by omega)

/-- Unconditional decomposition independence for Cartan root-vector elements of length at most `2`.
-/
theorem rootBracketH_sub_mem_of_length_le_two {L₁ L₂ : List (ι × ℕ)} {r : ℕ}
    (hlen : L₁.length ≤ 2) (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r + 1) (hsum₂ : (L₂.map Prod.snd).sum = r + 1) :
    rootBracketH A d L₁ - rootBracketH A d L₂ ∈ yangianFiltration A d r :=
  rootBracketH_sub_mem_of_rootBracketNeg hfst
    (rootBracketNeg_sub_mem_of_length_le_two hlen hfst hsum₁ hsum₂)

/-- Decomposition independence for length-3 raising brackets on any triangle-free triple. -/
theorem rootBracketPos_triple_sub_mem_yangianFiltration {i j k : ι}
    (htri : i = j ∨ j = k ∨ i = k ∨ A i j = 0 ∨ A i k = 0 ∨ A j k = 0)
    {a₁ b₁ c₁ a₂ b₂ c₂ r : ℕ} (h₁ : a₁ + b₁ + c₁ = r + 1) (h₂ : a₂ + b₂ + c₂ = r + 1) :
    rootBracketPos A d [(i, a₁), (j, b₁), (k, c₁)] -
      rootBracketPos A d [(i, a₂), (j, b₂), (k, c₂)] ∈ yangianFiltration A d r := by
  rw [rootBracketPos_eq_gen, rootBracketPos_eq_gen]
  exact rootBracketGen_triple_sub_mem (fun _ _ ↦ xPos_mem_yangianFiltration le_rfl)
    xPos_comm_shift_mem_yangianFiltration xPos_comm_xPos_of_cartan_zero htri h₁ h₂

/-- Decomposition independence for length-3 lowering brackets on any triangle-free triple. -/
theorem rootBracketNeg_triple_sub_mem_yangianFiltration {i j k : ι}
    (htri : i = j ∨ j = k ∨ i = k ∨ A i j = 0 ∨ A i k = 0 ∨ A j k = 0)
    {a₁ b₁ c₁ a₂ b₂ c₂ r : ℕ} (h₁ : a₁ + b₁ + c₁ = r + 1) (h₂ : a₂ + b₂ + c₂ = r + 1) :
    rootBracketNeg A d [(i, a₁), (j, b₁), (k, c₁)] -
      rootBracketNeg A d [(i, a₂), (j, b₂), (k, c₂)] ∈ yangianFiltration A d r := by
  rw [rootBracketNeg_eq_gen, rootBracketNeg_eq_gen]
  exact rootBracketGen_triple_sub_mem (fun _ _ ↦ xNeg_mem_yangianFiltration le_rfl)
    xNeg_comm_shift_mem_yangianFiltration xNeg_comm_xNeg_of_cartan_zero htri h₁ h₂

/-- Decomposition independence for length-3 Cartan root-vector elements on any triangle-free triple.
-/
theorem rootBracketH_triple_sub_mem_yangianFiltration {i j k : ι}
    (htri : i = j ∨ j = k ∨ i = k ∨ A i j = 0 ∨ A i k = 0 ∨ A j k = 0)
    {a₁ b₁ c₁ a₂ b₂ c₂ r : ℕ} (h₁ : a₁ + b₁ + c₁ = r + 1) (h₂ : a₂ + b₂ + c₂ = r + 1) :
    rootBracketH A d [(i, a₁), (j, b₁), (k, c₁)] -
      rootBracketH A d [(i, a₂), (j, b₂), (k, c₂)] ∈ yangianFiltration A d r :=
  rootBracketH_sub_mem_of_rootBracketNeg rfl
    (rootBracketNeg_triple_sub_mem_yangianFiltration htri h₁ h₂)

/-- Positive-degree (`0 < r`, `r - 1`) version of `rootBracketPos_sub_mem_of_nonadj_zero`. -/
theorem rootBracketPos_sub_mem_pred_of_nonadj_zero {L₁ L₂ : List (ι × ℕ)} {r : ℕ} (hr : 0 < r)
    (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r) (hsum₂ : (L₂.map Prod.snd).sum = r)
    (hnonadj : ∀ a b (ha : a < L₁.length) (hb : b < L₁.length),
      a + 2 ≤ b → L₁[a].1 ≠ L₁[b].1 ∧ A L₁[a].1 L₁[b].1 = 0) :
    rootBracketPos A d L₁ - rootBracketPos A d L₂ ∈ yangianFiltration A d (r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  exact rootBracketPos_sub_mem_of_nonadj_zero hfst hsum₁ hsum₂ hnonadj

/-- Positive-degree (`0 < r`, `r - 1`) version of `rootBracketNeg_sub_mem_of_nonadj_zero`. -/
theorem rootBracketNeg_sub_mem_pred_of_nonadj_zero {L₁ L₂ : List (ι × ℕ)} {r : ℕ} (hr : 0 < r)
    (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r) (hsum₂ : (L₂.map Prod.snd).sum = r)
    (hnonadj : ∀ a b (ha : a < L₁.length) (hb : b < L₁.length),
      a + 2 ≤ b → L₁[a].1 ≠ L₁[b].1 ∧ A L₁[a].1 L₁[b].1 = 0) :
    rootBracketNeg A d L₁ - rootBracketNeg A d L₂ ∈ yangianFiltration A d (r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  exact rootBracketNeg_sub_mem_of_nonadj_zero hfst hsum₁ hsum₂ hnonadj

/-- Positive-degree (`0 < r`, `r - 1`) version of `rootBracketH_sub_mem_of_nonadj_zero`. -/
theorem rootBracketH_sub_mem_pred_of_nonadj_zero {L₁ L₂ : List (ι × ℕ)} {r : ℕ} (hr : 0 < r)
    (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsum₁ : (L₁.map Prod.snd).sum = r) (hsum₂ : (L₂.map Prod.snd).sum = r)
    (hnonadj : ∀ a b (ha : a < L₁.length) (hb : b < L₁.length),
      a + 2 ≤ b → L₁[a].1 ≠ L₁[b].1 ∧ A L₁[a].1 L₁[b].1 = 0) :
    rootBracketH A d L₁ - rootBracketH A d L₂ ∈ yangianFiltration A d (r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  exact rootBracketH_sub_mem_of_nonadj_zero hfst hsum₁ hsum₂ hnonadj

end DecompositionIndependence

section ChevalleyInvolution

variable {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ)

private theorem nestedComm_smul_list {R : Type*} [Ring R] [Algebra ℂ R] :
    ∀ (cs : List ℂ) (xs : List R), cs.length = xs.length → ∀ (c : ℂ) (y : R),
      nestedComm (List.zipWith (· • ·) cs xs) (c • y) =
        (cs.prod * c) • nestedComm xs y
  | [], [], _, _, _ => by simp
  | a :: cs, x :: xs, hl, c, y => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zipWith_cons_cons, nestedComm_cons, List.prod_cons,
      nestedComm_smul_list cs xs hl c y, smul_mul_smul_comm]
    rw [mul_comm (cs.prod * c) a, ← smul_sub, mul_assoc]

/-- Underlying endomorphism of the involutive Chevalley automorphism of `Yangian A d`, sending
`xPos i r ↦ (-1)^r • xNeg i r`, `xNeg i r ↦ (-1)^r • xPos i r`, and
`hGen i r ↦ (-1)^(r + 1) • hGen i r`. -/
def chevalleyHom : Yangian A d →ₐ[ℂ] Yangian A d :=
  lift
    (fun i r ↦ ((-1 : ℂ) ^ r) • xNeg A d i r)
    (fun i r ↦ ((-1 : ℂ) ^ r) • xPos A d i r)
    (fun i r ↦ ((-1 : ℂ) ^ (r + 1)) • hGen A d i r)
    (fun i j r s ↦ by
      simp only [smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ (r + 1)), hGen_mul_hGen])
    (fun i j s ↦ by
      rw [pow_one, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ s),
        ← smul_sub, hGen_zero_comm_xNeg, neg_smul, smul_neg, smul_smul, smul_smul, ← neg_smul]
      congr 1; ring)
    (fun i j s ↦ by
      rw [pow_one, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ s),
        ← smul_sub, hGen_zero_comm_xPos, smul_smul, smul_smul]
      congr 1; ring)
    (fun i j r s ↦ by
      have hrel := hGen_succ_comm_xNeg (A := A) (d := d) i j r s
      have hsign1 : (-1 : ℂ) ^ (r + 2) * (-1 : ℂ) ^ s = (-1 : ℂ) ^ (r + s) := by
        rw [← pow_add, show r + 2 + s = r + s + 2 by omega, pow_add]; norm_num
      have hsign2 : (-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ (s + 1) = (-1 : ℂ) ^ (r + s) := by
        rw [← pow_add, show r + 1 + (s + 1) = r + s + 2 by omega, pow_add]; norm_num
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ s), ← smul_sub, hsign1,
        smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ (s + 1)), ← smul_sub, hsign2,
        ← smul_sub, hrel, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ s),
        ← smul_add, smul_smul, smul_smul]
      congr 1; rw [← pow_add]; ring)
    (fun i j r s ↦ by
      have hrel := hGen_succ_comm_xPos (A := A) (d := d) i j r s
      have hsign1 : (-1 : ℂ) ^ (r + 2) * (-1 : ℂ) ^ s = (-1 : ℂ) ^ (r + s) := by
        rw [← pow_add, show r + 2 + s = r + s + 2 by omega, pow_add]; norm_num
      have hsign2 : (-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ (s + 1) = (-1 : ℂ) ^ (r + s) := by
        rw [← pow_add, show r + 1 + (s + 1) = r + s + 2 by omega, pow_add]; norm_num
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ s), ← smul_sub, hsign1,
        smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ (s + 1)), ← smul_sub, hsign2,
        ← smul_sub, hrel, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ s),
        ← smul_add, smul_smul, smul_smul]
      congr 1; rw [← pow_add, show r + 1 + s = r + s + 1 by omega, pow_succ]; ring)
    (fun i r s ↦ by
      have hrel := xPos_comm_xNeg_same (A := A) (d := d) i s r
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ s), ← smul_sub, ← pow_add,
        show xNeg A d i r * xPos A d i s - xPos A d i s * xNeg A d i r =
          -(xPos A d i s * xNeg A d i r - xNeg A d i r * xPos A d i s) by abel,
        hrel, smul_neg, add_comm s r, pow_succ]
      module)
    (fun {i j} hij r s ↦ by
      have hrel := xPos_comm_xNeg_ne (A := A) (d := d) hij.symm s r
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ s), ← smul_sub,
        show xNeg A d i r * xPos A d j s - xPos A d j s * xNeg A d i r =
          -(xPos A d j s * xNeg A d i r - xNeg A d i r * xPos A d j s) by abel,
        hrel, neg_zero, smul_zero])
    (fun i j r s ↦ by
      have hrel := xNeg_succ_comm_xNeg (A := A) (d := d) i j r s
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ s), ← smul_sub, ← pow_add,
        smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ (s + 1)), ← smul_sub,
        ← pow_add, show r + (s + 1) = r + 1 + s by omega, ← smul_sub, hrel,
        smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ s), ← smul_add, ← pow_add,
        smul_smul, smul_smul]
      congr 1; rw [show r + 1 + s = r + s + 1 by omega, pow_succ]; ring)
    (fun i j r s ↦ by
      have hrel := xPos_succ_comm_xPos (A := A) (d := d) i j r s
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ s), ← smul_sub, ← pow_add,
        smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ (s + 1)), ← smul_sub,
        ← pow_add, show r + (s + 1) = r + 1 + s by omega, ← smul_sub, hrel,
        smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ s), ← smul_add, ← pow_add,
        smul_smul, smul_smul]
      congr 1; rw [show r + 1 + s = r + s + 1 by omega, pow_succ]; ring)
    (fun {i j} hij r s ↦ by
      have hterm : ∀ π : Equiv.Perm (Fin (1 - A i j).toNat),
          nestedComm (List.ofFn fun k ↦ ((-1 : ℂ) ^ r (π k)) • xNeg A d i (r (π k)))
            (((-1 : ℂ) ^ s) • xNeg A d j s) =
            ((-1 : ℂ) ^ ((∑ k, r k) + s)) •
              nestedComm (List.ofFn fun k ↦ xNeg A d i (r (π k))) (xNeg A d j s) := fun π ↦ by
        have hzip : (List.ofFn fun k ↦ ((-1 : ℂ) ^ r (π k)) • xNeg A d i (r (π k))) =
            List.zipWith (· • ·) (List.ofFn fun k ↦ (-1 : ℂ) ^ r (π k))
              (List.ofFn fun k ↦ xNeg A d i (r (π k))) :=
          List.ext_get (by simp) fun _ _ _ ↦ by simp
        rw [hzip, nestedComm_smul_list _ _ (by simp)]
        congr 1
        rw [List.prod_ofFn, Finset.prod_pow_eq_pow_sum, Equiv.sum_comp π, ← pow_add]
      simp_rw [hterm, ← Finset.smul_sum, serre_xNeg hij r s, smul_zero])
    (fun {i j} hij r s ↦ by
      have hterm : ∀ π : Equiv.Perm (Fin (1 - A i j).toNat),
          nestedComm (List.ofFn fun k ↦ ((-1 : ℂ) ^ r (π k)) • xPos A d i (r (π k)))
            (((-1 : ℂ) ^ s) • xPos A d j s) =
            ((-1 : ℂ) ^ ((∑ k, r k) + s)) •
              nestedComm (List.ofFn fun k ↦ xPos A d i (r (π k))) (xPos A d j s) := fun π ↦ by
        have hzip : (List.ofFn fun k ↦ ((-1 : ℂ) ^ r (π k)) • xPos A d i (r (π k))) =
            List.zipWith (· • ·) (List.ofFn fun k ↦ (-1 : ℂ) ^ r (π k))
              (List.ofFn fun k ↦ xPos A d i (r (π k))) :=
          List.ext_get (by simp) fun _ _ _ ↦ by simp
        rw [hzip, nestedComm_smul_list _ _ (by simp)]
        congr 1
        rw [List.prod_ofFn, Finset.prod_pow_eq_pow_sum, Equiv.sum_comp π, ← pow_add]
      simp_rw [hterm, ← Finset.smul_sum, serre_xPos hij r s, smul_zero])

@[simp] theorem chevalleyHom_xPos (i : ι) (r : ℕ) :
    chevalleyHom A d (xPos A d i r) = ((-1 : ℂ) ^ r) • xNeg A d i r := lift_xPos ..

@[simp] theorem chevalleyHom_xNeg (i : ι) (r : ℕ) :
    chevalleyHom A d (xNeg A d i r) = ((-1 : ℂ) ^ r) • xPos A d i r := lift_xNeg ..

@[simp] theorem chevalleyHom_hGen (i : ι) (r : ℕ) :
    chevalleyHom A d (hGen A d i r) = ((-1 : ℂ) ^ (r + 1)) • hGen A d i r := lift_hGen ..

theorem chevalleyHom_comp_self :
    (chevalleyHom A d).comp (chevalleyHom A d) = AlgHom.id ℂ (Yangian A d) := by
  apply hom_ext <;> intro i r <;>
    simp [AlgHom.comp_apply, smul_smul, ← pow_add, ← two_mul, pow_mul]

/-- The involutive Chevalley `ℂ`-algebra automorphism of `Yangian A d` exchanging raising and
lowering generators via `xPos i r ↦ (-1)^r • xNeg i r`, `xNeg i r ↦ (-1)^r • xPos i r`, and
`hGen i r ↦ (-1)^(r + 1) • hGen i r`. -/
def chevalleyInvolution : Yangian A d ≃ₐ[ℂ] Yangian A d :=
  AlgEquiv.ofAlgHom (chevalleyHom A d) (chevalleyHom A d)
    (chevalleyHom_comp_self A d) (chevalleyHom_comp_self A d)

@[simp] theorem chevalleyInvolution_xPos (i : ι) (r : ℕ) :
    chevalleyInvolution A d (xPos A d i r) = ((-1 : ℂ) ^ r) • xNeg A d i r :=
  chevalleyHom_xPos A d i r

@[simp] theorem chevalleyInvolution_xNeg (i : ι) (r : ℕ) :
    chevalleyInvolution A d (xNeg A d i r) = ((-1 : ℂ) ^ r) • xPos A d i r :=
  chevalleyHom_xNeg A d i r

@[simp] theorem chevalleyInvolution_hGen (i : ι) (r : ℕ) :
    chevalleyInvolution A d (hGen A d i r) = ((-1 : ℂ) ^ (r + 1)) • hGen A d i r :=
  chevalleyHom_hGen A d i r

@[simp] theorem chevalleyInvolution_symm :
    (chevalleyInvolution A d).symm = chevalleyInvolution A d := by rfl

@[simp] theorem chevalleyInvolution_apply_apply (x : Yangian A d) :
    chevalleyInvolution A d (chevalleyInvolution A d x) = x :=
  (chevalleyInvolution A d).symm_apply_apply x

/-- `chevalleyInvolution` preserves every degree filtration piece `yangianFiltration A d r`. -/
theorem chevalleyInvolution_mem_yangianFiltration {A : Matrix ι ι ℤ} {d : ι → ℂ} {r : ℕ}
    {x : Yangian A d} (hx : x ∈ yangianFiltration A d r) :
    chevalleyInvolution A d x ∈ yangianFiltration A d r := by
  refine Submodule.span_induction
    (p := fun y _ ↦ chevalleyInvolution A d y ∈ yangianFiltration A d r)
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun c _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hx
  rintro _ ⟨L, hL, rfl⟩
  have hprod : ∀ M : List (Generator ι),
      chevalleyInvolution A d (M.map (generator A d)).prod ∈
        yangianFiltration A d (M.map Generator.deg).sum := by
    intro M; induction M with
    | nil => simp
    | cons g ms ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul]
      refine mul_mem_yangianFiltration ?_ ih
      cases g with
      | xPos i s =>
        rw [← xPos_def, chevalleyInvolution_xPos]
        exact Submodule.smul_mem _ _ (xNeg_mem_yangianFiltration le_rfl)
      | xNeg i s =>
        rw [← xNeg_def, chevalleyInvolution_xNeg]
        exact Submodule.smul_mem _ _ (xPos_mem_yangianFiltration le_rfl)
      | hGen i s =>
        rw [← hGen_def, chevalleyInvolution_hGen]
        exact Submodule.smul_mem _ _ (hGen_mem_yangianFiltration le_rfl)
  exact yangianFiltration_mono hL (hprod L)

/-- `chevalleyInvolution` sends `rootBracketPos A d L` to `(-1)^(∑ r_k) • rootBracketNeg A d L`. -/
theorem chevalleyInvolution_rootBracketPos {A : Matrix ι ι ℤ} {d : ι → ℂ} :
    ∀ L : List (ι × ℕ),
      chevalleyInvolution A d (rootBracketPos A d L) =
        ((-1 : ℂ) ^ (L.map Prod.snd).sum) • rootBracketNeg A d L
  | [] => by simp
  | [(i, r)] => by simp
  | (i, r) :: p :: rest => by
    simp only [rootBracketPos_cons_cons, rootBracketNeg_cons_cons, map_sub, map_mul,
      chevalleyInvolution_xPos, chevalleyInvolution_rootBracketPos (p :: rest),
      List.map_cons, List.sum_cons, smul_mul_smul_comm]
    rw [mul_comm ((-1 : ℂ) ^ (p.2 + (rest.map Prod.snd).sum)) ((-1 : ℂ) ^ r),
      ← smul_sub, ← pow_add]

/-- `chevalleyInvolution` sends `rootBracketNeg A d L` to `(-1)^(∑ r_k) • rootBracketPos A d L`. -/
theorem chevalleyInvolution_rootBracketNeg {A : Matrix ι ι ℤ} {d : ι → ℂ} (L : List (ι × ℕ)) :
    chevalleyInvolution A d (rootBracketNeg A d L) =
      ((-1 : ℂ) ^ (L.map Prod.snd).sum) • rootBracketPos A d L := by
  have h := congr_arg (chevalleyInvolution A d)
    (chevalleyInvolution_rootBracketPos (A := A) (d := d) L)
  rw [chevalleyInvolution_apply_apply, map_smul] at h
  have h2 := congr_arg (((-1 : ℂ) ^ (L.map Prod.snd).sum) • ·) h
  simpa only [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] using
    h2.symm

end ChevalleyInvolution

end Yangian
