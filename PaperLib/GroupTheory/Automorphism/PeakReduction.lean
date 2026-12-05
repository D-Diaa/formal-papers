module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.Automorphism.RoseNorm

import PaperLib.GroupTheory.Automorphism.NielsenGeneration
import PaperLib.GroupTheory.Automorphism.OverlappingCut
import PaperLib.GroupTheory.Automorphism.WhiteheadAlgebra

/-!
# Whitehead Peak Reduction, Greedy Rose-Norm Descent, and Outer Rose-Norm Descent

This module completes general-rank Whitehead peak reduction and greedy rose-norm descent on
`MulAut (FreeGroup (Fin g))` and `MulAut.OutAut (FreeGroup (Fin g))`:

1. **Cyclic-norm integer powers, exponent-sum bounds, and rose-norm minimum**: `ℤ`-power scaling
   (`FreeGroup.cyclicNorm_zpow`), the abelianized $\ell^1$ bound
   (`FreeGroup.sum_natAbs_expSum_le_cyclicNorm`, `FreeGroup.two_le_cyclicNorm_of_expSum_ne_zero`),
   two-sided `MulAut.conj` invariance (`FreeGroup.roseNorm_conj_mul`,
   `FreeGroup.roseNorm_mul_conj`), and global minimality and equality characterization for $g \ge 2$
   (`FreeGroup.roseNorm_refl_le`, `FreeGroup.roseNorm_eq_refl_iff`).
2. **Geometric Whitehead cut sequences and Whitehead Peak Reduction**: bundled cuts
   `FreeGroup.GeometricCut`, sequential actions `FreeGroup.applyGeometricCut` and
   `FreeGroup.applyGeometricCuts`, step-norm profiles `FreeGroup.geometricCutStepNorms`,
   `MulEquiv.OuterEquiv` invariance (`FreeGroup.outerEquiv_roseNorm_eq`), and Whitehead Peak
   Reduction (`FreeGroup.exists_whitehead_peak_bypass`).
3. **Greedy rose-norm descent on $\mathrm{Aut}(F_g)$ and $\mathrm{Out}(F_g)$**: greedy descent on
   `MulAut (FreeGroup (Fin g))` (`FreeGroup.exists_geometricWhiteheadCut_roseNorm_lt`,
   `FreeGroup.exists_geometricWhiteheadCut_roseNorm_mul_lt`), well-defined outer rose norm
   `MulAut.OutAut.roseNorm` on `MulAut.OutAut (FreeGroup (Fin g))`, minimal-locus characterization
   (`MulAut.OutAut.roseNorm_one_le`, `MulAut.OutAut.roseNorm_le_one_iff`,
   `MulAut.OutAut.roseNorm_eq_one_iff`), greedy outer descent
   (`MulAut.OutAut.exists_geometricWhiteheadCut_roseNorm_lt`), and witnesses in ranks $2$ and $3$.

## Main declarations

- `FreeGroup.cyclicNorm_zpow`, `FreeGroup.sum_natAbs_expSum_le_cyclicNorm`,
  `FreeGroup.two_le_cyclicNorm_of_expSum_ne_zero`, `FreeGroup.roseNorm_conj_mul`,
  `FreeGroup.roseNorm_mul_conj`, `FreeGroup.roseNorm_refl_le`, `FreeGroup.roseNorm_eq_refl_iff`
- `FreeGroup.GeometricCut`, `FreeGroup.applyGeometricCut`, `FreeGroup.applyGeometricCuts`,
  `FreeGroup.geometricCutStepNorms`, `FreeGroup.outerEquiv_roseNorm_eq`,
  `FreeGroup.exists_whitehead_peak_bypass`
- `FreeGroup.exists_geometricWhiteheadCut_roseNorm_lt`,
  `FreeGroup.exists_geometricWhiteheadCut_roseNorm_mul_lt`
- `MulAut.OutAut.roseNorm`, `MulAut.OutAut.roseNorm_mk`, `MulAut.OutAut.roseNorm_outAutMk`,
  `MulAut.OutAut.roseNorm_one`, `MulAut.OutAut.roseNorm_one_le`,
  `MulAut.OutAut.roseNorm_le_one_iff`, `MulAut.OutAut.roseNorm_eq_one_iff`,
  `MulAut.OutAut.exists_geometricWhiteheadCut_roseNorm_lt`
- `FreeGroup.exists_nontrivial_whitehead_peak_bypass_fin_three`,
  `MulAut.OutAut.outAut_generatorInversion_fin_two_roseNorm_eq_one`,
  `MulAut.OutAut.outAut_nielsenMul_fin_two_roseNorm_gt_one`
-/

@[expose] public section

namespace FreeGroup

/-! ### 1. Cyclic-Norm Integer Powers, Exponent-Sum Bounds, and Rose-Norm Minimum -/

section CyclicNormAndRoseNormMinimum

/-- Homogeneous scaling of `FreeGroup.cyclicNorm` under integer powers: for every element
$u \in \mathrm{FreeGroup}(\alpha)$ and $n \in \mathbb{Z}$, $\|u^n\|_{\mathrm{cyc}} =
|n| \cdot \|u\|_{\mathrm{cyc}}$. -/
theorem cyclicNorm_zpow {α : Type*} (u : FreeGroup α) (n : ℤ) :
    (u ^ n).cyclicNorm = n.natAbs * u.cyclicNorm := by
  cases n with
  | ofNat k => exact cyclicNorm_pow u k
  | negSucc k => rw [zpow_negSucc, cyclicNorm_inv, cyclicNorm_pow]; rfl

private lemma sum_natAbs_expSum_mk_le_length {g : ℕ} :
    ∀ w : List (Fin g × Bool), ∑ k : Fin g, (expSum k (mk w)).natAbs ≤ w.length
  | [] => by simp [← one_eq_mk]
  | s :: rest => by
      have hcons : mk (s :: rest) = mk [s] * mk rest := by rw [mul_mk, List.singleton_append]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s.1), List.length_cons]
      have hhead : (expSum s.1 (mk (s :: rest))).natAbs ≤ 1 + (expSum s.1 (mk rest)).natAbs := by
        rw [hcons, expSum_mul]
        have hs1 : (expSum s.1 (mk [s])).natAbs = 1 := by
          rw [mk_singleton_eq]; cases s.2 <;> simp
        exact le_trans (Int.natAbs_add_le _ _) (by rw [hs1])
      have hrest : ∑ k ∈ Finset.univ.erase s.1, (expSum k (mk (s :: rest))).natAbs =
          ∑ k ∈ Finset.univ.erase s.1, (expSum k (mk rest)).natAbs :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hne : s.1 ≠ k := (Finset.mem_erase.mp hk).1.symm
          have hs0 : expSum k (mk [s]) = 0 := by rw [mk_singleton_eq]; cases s.2 <;> simp [hne]
          rw [hcons, expSum_mul, hs0, zero_add]
      have ih := sum_natAbs_expSum_mk_le_length rest
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s.1)] at ih
      rw [hrest]; omega

/-- For every $u \in \mathrm{FreeGroup}(\mathrm{Fin}\,g)$, the $\ell^1$ sum of generator exponent
sums is bounded above by the cyclically reduced word length:
$\sum_{k=0}^{g-1} |\mathrm{exp}_k(u)| \le \|u\|_{\mathrm{cyc}}$. -/
theorem sum_natAbs_expSum_le_cyclicNorm {g : ℕ} (u : FreeGroup (Fin g)) :
    ∑ k : Fin g, (expSum k u).natAbs ≤ u.cyclicNorm := by
  obtain ⟨w, z, _, hlen, hzu⟩ := exists_isCyclicallyReduced_conj u
  have hexp : ∀ k : Fin g, expSum k u = expSum k (mk w) := fun k ↦ by rw [← hzu, expSum_conj]
  simp_rw [hexp, ← hlen]
  exact sum_natAbs_expSum_mk_le_length w

/-- If $u \in \mathrm{FreeGroup}(\mathrm{Fin}\,g)$ has nonzero exponent sums at two distinct
generators $k_1 \ne k_2$, then $2 \le \|u\|_{\mathrm{cyc}}$. -/
theorem two_le_cyclicNorm_of_expSum_ne_zero {g : ℕ} {u : FreeGroup (Fin g)} {k₁ k₂ : Fin g}
    (hne : k₁ ≠ k₂) (h1 : expSum k₁ u ≠ 0) (h2 : expSum k₂ u ≠ 0) :
    2 ≤ u.cyclicNorm := by
  have hp1 : 1 ≤ (expSum k₁ u).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr h1)
  have hp2 : 1 ≤ (expSum k₂ u).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr h2)
  have hpair : ∑ k ∈ ({k₁, k₂} : Finset (Fin g)), (expSum k u).natAbs ≤
      ∑ k : Fin g, (expSum k u).natAbs :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  rw [Finset.sum_pair hne] at hpair
  exact le_trans (by omega) (le_trans hpair (sum_natAbs_expSum_le_cyclicNorm u))

/-- Left multiplication in `MulAut (FreeGroup (Fin g))` by `MulAut.conj h` preserves `roseNorm`. -/
@[simp, grind =] theorem roseNorm_conj_mul {g : ℕ} (h : FreeGroup (Fin g))
    (Φ : MulAut (FreeGroup (Fin g))) : roseNorm (MulAut.conj h * Φ) = roseNorm Φ :=
  roseNorm_trans_conj Φ h

/-- Right multiplication in `MulAut (FreeGroup (Fin g))` by `MulAut.conj h` preserves `roseNorm`. -/
@[simp, grind =] theorem roseNorm_mul_conj {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (h : FreeGroup (Fin g)) : roseNorm (Φ * MulAut.conj h) = roseNorm Φ := by
  have hcomm : Φ * MulAut.conj h = MulAut.conj (Φ h) * Φ := by ext x; simp [MulAut.conj_apply]
  rw [hcomm, roseNorm_conj_mul]

/-- **Global minimum of `FreeGroup.roseNorm`**: for $g \ge 2$ and every
$\Phi \in \mathrm{Aut}(F_g)$, the identity automorphism minimizes `FreeGroup.roseNorm`. -/
theorem roseNorm_refl_le {g : ℕ} (hg : 2 ≤ g) (Φ : MulAut (FreeGroup (Fin g))) :
    roseNorm (MulEquiv.refl (FreeGroup (Fin g))) ≤ roseNorm Φ := by
  by_contra hlt; push Not at hlt
  obtain ⟨σ, ε, u, rfl⟩ := (roseNorm_le_refl_iff hg Φ).mp hlt.le
  rw [roseNorm_trans_conj, roseNorm_signedPermAut, roseNorm_refl] at hlt
  exact lt_irrefl _ hlt

/-- **Equality characterization of the minimal `FreeGroup.roseNorm` locus**: for $g \ge 2$ and
$\Phi \in \mathrm{Aut}(F_g)$, `roseNorm Φ = roseNorm 1` holds if and only if $\Phi$ is obtained by
post-composing a signed-permutation automorphism `signedPermAut σ ε` with `MulAut.conj u`. -/
theorem roseNorm_eq_refl_iff {g : ℕ} (hg : 2 ≤ g) (Φ : MulAut (FreeGroup (Fin g))) :
    roseNorm Φ = roseNorm (MulEquiv.refl (FreeGroup (Fin g))) ↔
      ∃ (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) (u : FreeGroup (Fin g)),
        Φ = (signedPermAut σ ε).trans (MulAut.conj u) := by
  rw [← roseNorm_le_refl_iff hg Φ]
  exact ⟨le_of_eq, fun hle ↦ le_antisymm hle (roseNorm_refl_le hg Φ)⟩

end CyclicNormAndRoseNormMinimum

/-! ### 2. Geometric Whitehead Cut Sequences and Outer-Equivalence Invariance -/

section GeometricCutSequences

/-- Bundled geometric Whitehead cut $(A, a)$ on $\mathrm{Fin}\,g \times \mathrm{Bool}$ satisfying
`FreeGroup.IsGeometricWhiteheadCut A a` ($2 \le |A| \le 2g - 2$). -/
abbrev GeometricCut (g : ℕ) : Type :=
  { p : Finset (Fin g × Bool) × (Fin g × Bool) // IsGeometricWhiteheadCut p.1 p.2 }

/-- Post-composes $\Phi \in \mathrm{Aut}(F_g)$ with the geometric Whitehead cut automorphism
associated to `c : GeometricCut g`. -/
noncomputable def applyGeometricCut {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (c : GeometricCut g) : MulAut (FreeGroup (Fin g)) :=
  Φ.trans (whiteheadAut c.1.1 c.1.2)

/-- Definitional formula for `FreeGroup.applyGeometricCut`. -/
theorem applyGeometricCut_def {g : ℕ} (Φ : MulAut (FreeGroup (Fin g))) (c : GeometricCut g) :
    applyGeometricCut Φ c = Φ.trans (whiteheadAut c.1.1 c.1.2) := rfl

/-- Pointwise evaluation of `FreeGroup.applyGeometricCut`. -/
@[simp, grind =] theorem applyGeometricCut_apply {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (c : GeometricCut g) (x : FreeGroup (Fin g)) :
    applyGeometricCut Φ c x = whiteheadAut c.1.1 c.1.2 (Φ x) := rfl

/-- Iteratively post-composes $\Phi \in \mathrm{Aut}(F_g)$ along a list of geometric Whitehead cuts
`L : List (GeometricCut g)` from left to right. -/
noncomputable def applyGeometricCuts {g : ℕ} (Φ : MulAut (FreeGroup (Fin g))) :
    List (GeometricCut g) → MulAut (FreeGroup (Fin g))
  | [] => Φ
  | c :: cs => applyGeometricCuts (applyGeometricCut Φ c) cs

/-- Fold-left characterization of `FreeGroup.applyGeometricCuts`. -/
theorem applyGeometricCuts_def {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (L : List (GeometricCut g)) :
    applyGeometricCuts Φ L = L.foldl applyGeometricCut Φ := by
  induction L generalizing Φ with | nil => rfl | cons c _ ih => exact ih (applyGeometricCut Φ c)

/-- Applying the empty list of geometric Whitehead cuts leaves `Φ` unchanged. -/
@[simp, grind =] theorem applyGeometricCuts_nil {g : ℕ} (Φ : MulAut (FreeGroup (Fin g))) :
    applyGeometricCuts Φ [] = Φ := rfl

/-- Cons recursion rule for `FreeGroup.applyGeometricCuts`. -/
@[simp, grind =] theorem applyGeometricCuts_cons {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (c : GeometricCut g) (cs : List (GeometricCut g)) :
    applyGeometricCuts Φ (c :: cs) = applyGeometricCuts (applyGeometricCut Φ c) cs := rfl

/-- Applying a concatenated sequence `L₁ ++ L₂` of geometric Whitehead cuts applies `L₁` followed
by `L₂`. -/
theorem applyGeometricCuts_append {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (L₁ L₂ : List (GeometricCut g)) :
    applyGeometricCuts Φ (L₁ ++ L₂) = applyGeometricCuts (applyGeometricCuts Φ L₁) L₂ := by
  induction L₁ generalizing Φ with | nil => rfl | cons c _ ih => exact ih (applyGeometricCut Φ c)

/-- Sequence of intermediate `FreeGroup.roseNorm` values visited at each step when applying a list
of geometric Whitehead cuts `L : List (GeometricCut g)` starting from $\Phi \in \mathrm{Aut}(F_g)$.
-/
noncomputable def geometricCutStepNorms {g : ℕ} (Φ : MulAut (FreeGroup (Fin g))) :
    List (GeometricCut g) → List ℕ
  | [] => []
  | c :: cs =>
      roseNorm (applyGeometricCut Φ c) :: geometricCutStepNorms (applyGeometricCut Φ c) cs

/-- Explicit match formula for `FreeGroup.geometricCutStepNorms`. -/
theorem geometricCutStepNorms_def {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (L : List (GeometricCut g)) :
    geometricCutStepNorms Φ L =
      match L with
      | [] => []
      | c :: cs =>
          roseNorm (applyGeometricCut Φ c) :: geometricCutStepNorms (applyGeometricCut Φ c) cs := by
  cases L <;> rfl

/-- The empty cut sequence visits no intermediate `FreeGroup.roseNorm` steps. -/
@[simp, grind =] theorem geometricCutStepNorms_nil {g : ℕ} (Φ : MulAut (FreeGroup (Fin g))) :
    geometricCutStepNorms Φ [] = [] := rfl

/-- Cons recursion rule for `FreeGroup.geometricCutStepNorms`. -/
@[simp, grind =] theorem geometricCutStepNorms_cons {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (c : GeometricCut g) (cs : List (GeometricCut g)) :
    geometricCutStepNorms Φ (c :: cs) =
      roseNorm (applyGeometricCut Φ c) :: geometricCutStepNorms (applyGeometricCut Φ c) cs := rfl

/-- Step-norm profile of a concatenated geometric Whitehead cut sequence `L₁ ++ L₂`. -/
theorem geometricCutStepNorms_append {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (L₁ L₂ : List (GeometricCut g)) :
    geometricCutStepNorms Φ (L₁ ++ L₂) =
      geometricCutStepNorms Φ L₁ ++ geometricCutStepNorms (applyGeometricCuts Φ L₁) L₂ := by
  induction L₁ generalizing Φ with | nil => rfl | cons c _ ih =>
    simp only [List.cons_append, geometricCutStepNorms_cons, applyGeometricCuts_cons, ih]

/-- The step-norm profile has the same length as the geometric Whitehead cut list. -/
@[simp, grind =] theorem length_geometricCutStepNorms {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (L : List (GeometricCut g)) : (geometricCutStepNorms Φ L).length = L.length := by
  induction L generalizing Φ with
  | nil => rfl | cons _ _ ih => simp only [geometricCutStepNorms_cons, List.length_cons, ih]

private def invCut {g : ℕ} (c : GeometricCut g) : GeometricCut g :=
  ⟨(insert (SignedGen.bar c.1.2) (c.1.1.erase c.1.2), SignedGen.bar c.1.2), c.2.inv_cut⟩

private def mapCut {g : ℕ} (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) (c : GeometricCut g) :
    GeometricCut g :=
  ⟨(c.1.1.map (signedPermLetter σ ε).toEmbedding, signedPermLetter σ ε c.1.2),
   c.2.map_signedPermLetter σ ε⟩

private lemma applyGeometricCut_signedPermAut_left {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) (c : GeometricCut g) :
    applyGeometricCut (Φ.trans (signedPermAut σ ε)) (mapCut σ ε c) =
      (applyGeometricCut Φ c).trans (signedPermAut σ ε) := by
  dsimp only [applyGeometricCut, mapCut]
  have h := signedPermAut_trans_whiteheadAut σ ε c.1.1 c.1.2
  exact MulEquiv.ext fun x ↦ DFunLike.congr_fun h (Φ x)

private lemma applyGeometricCuts_mapCut {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) (L : List (GeometricCut g)) :
    applyGeometricCuts (Φ.trans (signedPermAut σ ε)) (L.map (mapCut σ ε)) =
      (applyGeometricCuts Φ L).trans (signedPermAut σ ε) := by
  induction L generalizing Φ with
  | nil => rfl | cons _ _ ih =>
    simp only [List.map_cons, applyGeometricCuts_cons, applyGeometricCut_signedPermAut_left, ih]

private lemma geometricCutStepNorms_mapCut {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) (L : List (GeometricCut g)) :
    geometricCutStepNorms (Φ.trans (signedPermAut σ ε)) (L.map (mapCut σ ε)) =
      geometricCutStepNorms Φ L := by
  induction L generalizing Φ with
  | nil => rfl | cons _ _ ih =>
    simp only [List.map_cons, geometricCutStepNorms_cons, applyGeometricCut_signedPermAut_left,
      roseNorm_trans_signedPermAut, ih]

private lemma outerEquiv_trans_right {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    {e₁ e₂ : G₁ ≃* G₂} (h : MulEquiv.OuterEquiv e₁ e₂) (f : G₂ ≃* G₃) :
    MulEquiv.OuterEquiv (e₁.trans f) (e₂.trans f) := by
  rw [MulEquiv.outerEquiv_iff] at h ⊢
  rcases h with ⟨u, hu⟩
  exact ⟨f u, fun x ↦ by simp only [MulEquiv.trans_apply, hu x, _root_.map_mul, _root_.map_inv]⟩

/-- Outer-equivalent automorphisms of `FreeGroup (Fin g)` have equal `FreeGroup.roseNorm`. -/
theorem outerEquiv_roseNorm_eq {g : ℕ} {Φ₁ Φ₂ : MulAut (FreeGroup (Fin g))}
    (h : MulEquiv.OuterEquiv Φ₁ Φ₂) : roseNorm Φ₁ = roseNorm Φ₂ := by
  rw [MulEquiv.outerEquiv_iff] at h
  rcases h with ⟨u, hu⟩
  have heq : Φ₂ = Φ₁.trans (MulAut.conj u) := by ext x; exact hu x
  rw [heq, roseNorm_trans_conj]

private lemma outerEquiv_applyGeometricCut {g : ℕ} {Φ₁ Φ₂ : MulAut (FreeGroup (Fin g))}
    (h : MulEquiv.OuterEquiv Φ₁ Φ₂) (c : GeometricCut g) :
    MulEquiv.OuterEquiv (applyGeometricCut Φ₁ c) (applyGeometricCut Φ₂ c) :=
  outerEquiv_trans_right h (whiteheadAut c.1.1 c.1.2)

private lemma outerEquiv_applyGeometricCuts {g : ℕ} {Φ₁ Φ₂ : MulAut (FreeGroup (Fin g))}
    (h : MulEquiv.OuterEquiv Φ₁ Φ₂) (L : List (GeometricCut g)) :
    MulEquiv.OuterEquiv (applyGeometricCuts Φ₁ L) (applyGeometricCuts Φ₂ L) := by
  induction L generalizing Φ₁ Φ₂ with
  | nil => exact h | cons c _ ih => exact ih (outerEquiv_applyGeometricCut h c)

private lemma outerEquiv_geometricCutStepNorms {g : ℕ} {Φ₁ Φ₂ : MulAut (FreeGroup (Fin g))}
    (h : MulEquiv.OuterEquiv Φ₁ Φ₂) (L : List (GeometricCut g)) :
    geometricCutStepNorms Φ₁ L = geometricCutStepNorms Φ₂ L := by
  induction L generalizing Φ₁ Φ₂ with
  | nil => rfl
  | cons c _ ih =>
    have hc := outerEquiv_applyGeometricCut h c
    simp only [geometricCutStepNorms_cons, outerEquiv_roseNorm_eq hc, ih hc]

end GeometricCutSequences

/-! ### 3. Whitehead Peak Reduction -/

section WhiteheadPeakReduction

private lemma outerEquiv_whiteheadAut_compl {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (X : Finset (Fin g × Bool)) (x : Fin g × Bool) :
    MulEquiv.OuterEquiv (Φ.trans (whiteheadAut X x))
      (Φ.trans (whiteheadAut (Xᶜ) (SignedGen.bar x))) := by
  rw [whiteheadAut_compl_eq_trans_conj, MulEquiv.outerEquiv_iff]
  exact ⟨(mk [x])⁻¹, fun _ ↦ rfl⟩

private lemma disjoint_peak_case3a {g : ℕ} (Φ : MulAut (FreeGroup (Fin g))) {M : ℕ}
    (X Y : Finset (Fin g × Bool)) (x : Fin g × Bool)
    (hX : IsGeometricWhiteheadCut X x) (hY : IsGeometricWhiteheadCut Y (SignedGen.bar x))
    (hdXY : Disjoint X Y)
    (hY_lt : roseNorm (Φ.trans (whiteheadAut Y (SignedGen.bar x))) < M) :
    ∃ byp : List (GeometricCut g),
      (∀ n ∈ geometricCutStepNorms (Φ.trans (whiteheadAut X x)) byp, n < M) ∧
      MulEquiv.OuterEquiv (applyGeometricCuts (Φ.trans (whiteheadAut X x)) byp)
        (Φ.trans (whiteheadAut Y (SignedGen.bar x))) := by
  by_cases huniv : X ∪ Y = Finset.univ
  · have hYXc : Y = Xᶜ := by
      ext s; rw [Finset.mem_compl]
      exact ⟨fun hsY hsX ↦ Finset.disjoint_left.mp hdXY hsX hsY,
        fun hsX ↦ (Finset.mem_union.mp (huniv ▸ Finset.mem_univ s)).resolve_left hsX⟩
    subst hYXc
    exact ⟨[], by simp, outerEquiv_whiteheadAut_compl Φ X x⟩
  · let c₀ : GeometricCut g :=
      ⟨(X.erase x ∪ Y, SignedGen.bar x), isGeometric_case3a hX hY hdXY huniv⟩
    have hX_cut := ((isGeometricWhiteheadCut_iff X x).mp hX).1
    have hY_cut := ((isGeometricWhiteheadCut_iff Y (SignedGen.bar x)).mp hY).1
    have hend0 : applyGeometricCut (Φ.trans (whiteheadAut X x)) c₀ =
        Φ.trans (whiteheadAut Y (SignedGen.bar x)) := by
      dsimp only [applyGeometricCut, c₀]
      have hdisj_er :
          Disjoint ((insert (SignedGen.bar x) (X.erase x)).erase (SignedGen.bar x))
            (Y.erase (SignedGen.bar x)) := by
        rw [Finset.erase_insert fun h ↦
          ((isWhiteheadCut_iff X x).mp hX_cut).2 (Finset.mem_of_mem_erase h)]
        exact (hdXY.mono_left (Finset.erase_subset _ _)).mono_right (Finset.erase_subset _ _)
      have hun_eq : insert (SignedGen.bar x) (X.erase x) ∪ Y = X.erase x ∪ Y := by
        ext s; simp only [Finset.mem_union, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim
            (fun hs ↦ Or.inr (hs ▸ ((isWhiteheadCut_iff _ _).mp hY_cut).1)) Or.inl) Or.inr,
          fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inr h1)) Or.inr⟩
      have hsame := whiteheadAut_trans_same_letter hdisj_er
      rw [hun_eq, ← whiteheadAut_symm_eq X x] at hsame
      ext z; simpa using congrArg (· (whiteheadAut X x (Φ z))) hsame.symm
    refine ⟨[c₀], fun n hn ↦ ?_, ?_⟩
    · simp only [geometricCutStepNorms_cons, geometricCutStepNorms_nil, hend0,
        List.mem_singleton] at hn
      exact hn ▸ hY_lt
    · rw [applyGeometricCuts_cons, applyGeometricCuts_nil, hend0]
      exact MulEquiv.outerEquiv_refl _

private lemma applyGeometricCut_same_set_change_letter {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    {X : Finset (Fin g × Bool)} {u v : Fin g × Bool} (hu : IsWhiteheadCut X u)
    (hv : IsGeometricWhiteheadCut X v) (hne : u ≠ v) :
    let c : GeometricCut g :=
      ⟨(insert (SignedGen.bar u) (X.erase u), v),
       IsGeometricWhiteheadCut.insert_bar_erase_of_ne hu hv hne⟩
    let σ := (Equiv.swap u.1 v.1).symm
    let ε : Fin g → Bool := fun j ↦ signedSwapSign (SignedGen.bar u) v ((Equiv.swap u.1 v.1).symm j)
    applyGeometricCut (Φ.trans (whiteheadAut X u)) c =
      (Φ.trans (whiteheadAut X v)).trans (signedPermAut σ ε) := by
  intro c σ ε
  dsimp only [applyGeometricCut, c, σ, ε]
  rw [← signedPermAut_symm_eq]
  have hv_cut := ((isGeometricWhiteheadCut_iff X v).mp hv).1
  have hchg := whiteheadAut_same_set_change_letter hu hv_cut hne
  have h1 : (Φ.trans (whiteheadAut X u)).trans ((whiteheadAut X u).symm.trans (whiteheadAut X v)) =
      Φ.trans (whiteheadAut X v) := by ext z; simp
  rw [hchg] at h1
  ext z; apply (signedPermAut (Equiv.swap u.1 v.1) (signedSwapSign (SignedGen.bar u) v)).injective
  simpa using DFunLike.congr_fun h1 z

private lemma disjoint_peak_case3 {g : ℕ} {A B : Finset (Fin g × Bool)} {a b : Fin g × Bool}
    (ha : IsGeometricWhiteheadCut A a) (hb : IsGeometricWhiteheadCut B b)
    (hdisj : Disjoint A B) (Φ : MulAut (FreeGroup (Fin g))) {M : ℕ}
    (hsum_lt : roseNorm (Φ.trans (whiteheadAut A a)) + roseNorm (Φ.trans (whiteheadAut B b)) <
      2 * M)
    (hB_lt : roseNorm (Φ.trans (whiteheadAut B b)) < M)
    (haB : SignedGen.bar a ∈ B) (hbA : SignedGen.bar b ∈ A) :
    ∃ (byp : List (GeometricCut g)) (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool),
      (∀ n ∈ geometricCutStepNorms (Φ.trans (whiteheadAut A a)) byp, n < M) ∧
      MulEquiv.OuterEquiv (applyGeometricCuts (Φ.trans (whiteheadAut A a)) byp)
        ((Φ.trans (whiteheadAut B b)).trans (signedPermAut σ ε)) := by
  by_cases hab_bar : b = SignedGen.bar a
  · subst hab_bar
    obtain ⟨byp, hbyp_lt, hbyp_oe⟩ := disjoint_peak_case3a Φ A B a ha hb hdisj hB_lt
    exact ⟨byp, Equiv.refl _, fun _ ↦ true, hbyp_lt, by rwa [signedPermAut_refl]⟩
  · have ha_cut := ((isGeometricWhiteheadCut_iff A a).mp ha).1
    have hb_cut := ((isGeometricWhiteheadCut_iff B b).mp hb).1
    have hcons := roseNorm_change_letter_add_eq ha_cut hb_cut hdisj haB hbA Φ
    have hBa_geom : IsGeometricWhiteheadCut B (SignedGen.bar a) :=
      hb.bar_of_disjoint ha_cut hdisj haB
    have hAb_geom : IsGeometricWhiteheadCut A (SignedGen.bar b) :=
      ha.bar_of_disjoint hb_cut hdisj.symm hbA
    have hBa_cut := ((isGeometricWhiteheadCut_iff _ _).mp hBa_geom).1
    rcases (by omega :
        roseNorm (Φ.trans (whiteheadAut B (SignedGen.bar a))) < M ∨
        roseNorm (Φ.trans (whiteheadAut A (SignedGen.bar b))) < M) with hBa_lt | hAb_lt
    · obtain ⟨byp₁, hbyp₁_lt, hbyp₁_oe⟩ := disjoint_peak_case3a Φ A B a ha hBa_geom hdisj hBa_lt
      let c₂ : GeometricCut g :=
        ⟨(insert (SignedGen.bar (SignedGen.bar a)) (B.erase (SignedGen.bar a)), b),
         IsGeometricWhiteheadCut.insert_bar_erase_of_ne hBa_cut hb (Ne.symm hab_bar)⟩
      have hstep2 := applyGeometricCut_same_set_change_letter Φ hBa_cut hb (Ne.symm hab_bar)
      refine ⟨byp₁ ++ [c₂], (Equiv.swap (SignedGen.bar a).1 b.1).symm,
        fun j ↦ signedSwapSign (SignedGen.bar (SignedGen.bar a)) b
          ((Equiv.swap (SignedGen.bar a).1 b.1).symm j), ?_, ?_⟩
      · intro n hn
        rw [geometricCutStepNorms_append, outerEquiv_geometricCutStepNorms hbyp₁_oe,
          List.mem_append] at hn
        rcases hn with h1 | h2
        · exact hbyp₁_lt _ h1
        · simp only [geometricCutStepNorms_cons, geometricCutStepNorms_nil,
            List.mem_singleton] at h2
          rw [h2]; dsimp only [c₂]; rw [hstep2, roseNorm_trans_signedPermAut]; exact hB_lt
      · rw [applyGeometricCuts_append]
        have hoe2 := outerEquiv_applyGeometricCuts hbyp₁_oe [c₂]
        simp only [applyGeometricCuts_cons, applyGeometricCuts_nil] at hoe2 ⊢
        dsimp only [c₂] at hoe2; rwa [hstep2] at hoe2
    · have hab_ne' : a ≠ SignedGen.bar b := fun h ↦ hab_bar (by rw [h, SignedGen.bar_bar])
      let c₁ : GeometricCut g :=
        ⟨(insert (SignedGen.bar a) (A.erase a), SignedGen.bar b),
         IsGeometricWhiteheadCut.insert_bar_erase_of_ne ha_cut hAb_geom hab_ne'⟩
      let σ_i := (Equiv.swap a.1 (SignedGen.bar b).1).symm
      let ε_i : Fin g → Bool := fun j ↦ signedSwapSign (SignedGen.bar a) (SignedGen.bar b) (σ_i j)
      have hstep1 : applyGeometricCut (Φ.trans (whiteheadAut A a)) c₁ =
          (Φ.trans (whiteheadAut A (SignedGen.bar b))).trans (signedPermAut σ_i ε_i) :=
        applyGeometricCut_same_set_change_letter Φ ha_cut hAb_geom hab_ne'
      have hb_eq_bar : b = SignedGen.bar (SignedGen.bar b) := (SignedGen.bar_bar b).symm
      obtain ⟨byp₂, hbyp₂_lt, hbyp₂_oe⟩ :=
        disjoint_peak_case3a Φ A B (SignedGen.bar b) hAb_geom (hb_eq_bar ▸ hb) hdisj
          (hb_eq_bar ▸ hB_lt)
      rw [← hb_eq_bar] at hbyp₂_oe
      refine ⟨c₁ :: byp₂.map (mapCut σ_i ε_i), σ_i, ε_i, ?_, ?_⟩
      · intro n hn
        simp only [geometricCutStepNorms_cons, hstep1, geometricCutStepNorms_mapCut,
          roseNorm_trans_signedPermAut, List.mem_cons] at hn
        exact hn.elim (fun h ↦ h ▸ hAb_lt) (hbyp₂_lt n)
      · rw [applyGeometricCuts_cons, hstep1, applyGeometricCuts_mapCut]
        exact outerEquiv_trans_right hbyp₂_oe (signedPermAut σ_i ε_i)

private lemma two_step_bypass {g : ℕ} {Φ₀ Ψ : MulAut (FreeGroup (Fin g))} {M : ℕ}
    (c₁ c₂ : GeometricCut g) (h₁ : roseNorm (applyGeometricCut Φ₀ c₁) < M) (hΨ : roseNorm Ψ < M)
    (hend : applyGeometricCut (applyGeometricCut Φ₀ c₁) c₂ = Ψ) :
    ∃ (byp : List (GeometricCut g)) (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool),
      (∀ n ∈ geometricCutStepNorms Φ₀ byp, n < M) ∧
      MulEquiv.OuterEquiv (applyGeometricCuts Φ₀ byp) (Ψ.trans (signedPermAut σ ε)) := by
  refine ⟨[c₁, c₂], Equiv.refl _, fun _ ↦ true, fun n hn ↦ ?_, ?_⟩
  · simp only [geometricCutStepNorms_cons, geometricCutStepNorms_nil, hend, List.mem_cons,
      List.not_mem_nil, or_false] at hn
    exact hn.elim (fun h ↦ h ▸ h₁) (fun h ↦ h ▸ hΨ)
  · simp only [applyGeometricCuts_cons, applyGeometricCuts_nil, hend, signedPermAut_refl]
    exact MulEquiv.outerEquiv_refl _

private lemma disjoint_peak_bypass {g : ℕ} {A B : Finset (Fin g × Bool)} {a b : Fin g × Bool}
    (ha : IsGeometricWhiteheadCut A a) (hb : IsGeometricWhiteheadCut B b)
    (hdisj : Disjoint A B) (Φ : MulAut (FreeGroup (Fin g))) {M : ℕ}
    (hM : roseNorm Φ = M) (hA_le : roseNorm (Φ.trans (whiteheadAut A a)) ≤ M)
    (hB_lt : roseNorm (Φ.trans (whiteheadAut B b)) < M) :
    ∃ (byp : List (GeometricCut g)) (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool),
      (∀ n ∈ geometricCutStepNorms (Φ.trans (whiteheadAut A a)) byp, n < M) ∧
      MulEquiv.OuterEquiv (applyGeometricCuts (Φ.trans (whiteheadAut A a)) byp)
        ((Φ.trans (whiteheadAut B b)).trans (signedPermAut σ ε)) := by
  have ha_cut := ((isGeometricWhiteheadCut_iff A a).mp ha).1
  have hb_cut := ((isGeometricWhiteheadCut_iff B b).mp hb).1
  have hsum_lt : roseNorm (Φ.trans (whiteheadAut A a)) + roseNorm (Φ.trans (whiteheadAut B b)) <
      2 * M := by omega
  by_cases haB : SignedGen.bar a ∉ B
  · have hadd := roseNorm_disjoint_whiteheadAut_add_eq ha_cut hb_cut hdisj haB Φ
    have hAB_lt : roseNorm ((Φ.trans (whiteheadAut A a)).trans (whiteheadAut B b)) < M := by omega
    by_cases hbA : SignedGen.bar b ∉ A
    · refine two_step_bypass ⟨(B, b), hb⟩ (invCut ⟨(A, a), ha⟩) hAB_lt hB_lt ?_
      dsimp only [applyGeometricCut, invCut]; rw [← whiteheadAut_symm_eq A a]
      have hcomm := whiteheadAut_comm_of_disjoint ha_cut hb_cut hdisj haB hbA
      ext x; simpa using congrArg (whiteheadAut A a).symm (DFunLike.congr_fun hcomm (Φ x))
    · push Not at hbA
      refine two_step_bypass ⟨(B, b), hb⟩
        (invCut ⟨((A ∪ B).erase b, a), isGeometric_case2 ha hb hdisj haB⟩) hAB_lt hB_lt ?_
      dsimp only [applyGeometricCut, invCut]; rw [← whiteheadAut_symm_eq ((A ∪ B).erase b) a]
      have hexch := whiteheadAut_inv_trans_of_disjoint_bar_mem ha_cut hb_cut hdisj haB hbA
      ext x; simpa using congrArg (whiteheadAut ((A ∪ B).erase b) a).symm
        (DFunLike.congr_fun hexch (Φ x))
  · push Not at haB
    by_cases hbA : SignedGen.bar b ∉ A
    · have hadd := roseNorm_disjoint_whiteheadAut_add_eq hb_cut ha_cut hdisj.symm hbA Φ
      have hBA_lt : roseNorm ((Φ.trans (whiteheadAut B b)).trans (whiteheadAut A a)) < M := by
        omega
      let c₁ : GeometricCut g := ⟨((B ∪ A).erase a, b), isGeometric_case2 hb ha hdisj.symm hbA⟩
      have hexch := whiteheadAut_inv_trans_of_disjoint_bar_mem hb_cut ha_cut hdisj.symm hbA haB
      have hstep1 : applyGeometricCut (Φ.trans (whiteheadAut A a)) c₁ =
          (Φ.trans (whiteheadAut B b)).trans (whiteheadAut A a) :=
        MulEquiv.ext fun x ↦ DFunLike.congr_fun hexch.symm (Φ x)
      refine two_step_bypass c₁ (invCut ⟨(A, a), ha⟩) (hstep1 ▸ hBA_lt) hB_lt ?_
      rw [hstep1]; dsimp only [applyGeometricCut, invCut]
      rw [← whiteheadAut_symm_eq A a]; ext x; simp
    · push Not at hbA
      exact disjoint_peak_case3 ha hb hdisj Φ hsum_lt hB_lt haB hbA

private lemma disjoint_left_orient_bypass {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b : Fin g × Bool} (ha : IsGeometricWhiteheadCut A a) (hb : IsGeometricWhiteheadCut B b)
    (hd : Disjoint A B ∨ Disjoint A (Bᶜ)) (Φ : MulAut (FreeGroup (Fin g))) {M : ℕ}
    (hM : roseNorm Φ = M) (hA_le : roseNorm (Φ.trans (whiteheadAut A a)) ≤ M)
    (hB_lt : roseNorm (Φ.trans (whiteheadAut B b)) < M) :
    ∃ (byp : List (GeometricCut g)) (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool),
      (∀ n ∈ geometricCutStepNorms (Φ.trans (whiteheadAut A a)) byp, n < M) ∧
      MulEquiv.OuterEquiv (applyGeometricCuts (Φ.trans (whiteheadAut A a)) byp)
        ((Φ.trans (whiteheadAut B b)).trans (signedPermAut σ ε)) := by
  rcases hd with hd1 | hd2
  · exact disjoint_peak_bypass ha hb hd1 Φ hM hA_le hB_lt
  · have hBc_lt : roseNorm (Φ.trans (whiteheadAut (Bᶜ) (SignedGen.bar b))) < M := by
      rwa [roseNorm_trans_whiteheadAut_compl]
    obtain ⟨byp, σ, ε, hlt, hoe⟩ := disjoint_peak_bypass ha hb.compl_bar hd2 Φ hM hA_le hBc_lt
    exact ⟨byp, σ, ε, hlt, MulEquiv.outerEquiv_trans hoe
      (outerEquiv_trans_right (MulEquiv.outerEquiv_symm (outerEquiv_whiteheadAut_compl Φ B b))
        (signedPermAut σ ε))⟩

private lemma disjoint_any_orient_bypass {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b : Fin g × Bool} (ha : IsGeometricWhiteheadCut A a) (hb : IsGeometricWhiteheadCut B b)
    (hdisj_any : Disjoint A B ∨ Disjoint A (Bᶜ) ∨ Disjoint (Aᶜ) B ∨ Disjoint (Aᶜ) (Bᶜ))
    (Φ : MulAut (FreeGroup (Fin g))) {M : ℕ} (hM : roseNorm Φ = M)
    (hA_le : roseNorm (Φ.trans (whiteheadAut A a)) ≤ M)
    (hB_lt : roseNorm (Φ.trans (whiteheadAut B b)) < M) :
    ∃ (byp : List (GeometricCut g)) (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool),
      (∀ n ∈ geometricCutStepNorms (Φ.trans (whiteheadAut A a)) byp, n < M) ∧
      MulEquiv.OuterEquiv (applyGeometricCuts (Φ.trans (whiteheadAut A a)) byp)
        ((Φ.trans (whiteheadAut B b)).trans (signedPermAut σ ε)) := by
  rcases hdisj_any with hd1 | hd2 | hd34
  · exact disjoint_left_orient_bypass ha hb (Or.inl hd1) Φ hM hA_le hB_lt
  · exact disjoint_left_orient_bypass ha hb (Or.inr hd2) Φ hM hA_le hB_lt
  · have hoeA := outerEquiv_whiteheadAut_compl Φ A a
    have hAc_le : roseNorm (Φ.trans (whiteheadAut (Aᶜ) (SignedGen.bar a))) ≤ M := by
      rwa [roseNorm_trans_whiteheadAut_compl]
    obtain ⟨byp, σ, ε, hlt, hoe⟩ :=
      disjoint_left_orient_bypass ha.compl_bar hb hd34 Φ hM hAc_le hB_lt
    refine ⟨byp, σ, ε, ?_,
      MulEquiv.outerEquiv_trans (outerEquiv_applyGeometricCuts hoeA byp) hoe⟩
    rwa [outerEquiv_geometricCutStepNorms hoeA]

/-- **Whitehead Peak Reduction**: if $(A, a)$ and $(B, b)$ are geometric Whitehead cuts in rank $g$
and $\Phi \in \mathrm{Aut}(F_g)$ has `roseNorm Φ = M` with
`roseNorm (Φ.trans (whiteheadAut A a)) ≤ M` and `roseNorm (Φ.trans (whiteheadAut B b)) < M`, then
there exist a finite sequence `byp : List (GeometricCut g)` of geometric Whitehead cuts and a
signed permutation `(σ, ε)` such that every intermediate step in
`geometricCutStepNorms (Φ.trans (whiteheadAut A a)) byp` has `roseNorm` strictly less than `M`, and
`applyGeometricCuts (Φ.trans (whiteheadAut A a)) byp` is outer-equivalent to
`(Φ.trans (whiteheadAut B b)).trans (signedPermAut σ ε)`. -/
theorem exists_whitehead_peak_bypass {g : ℕ} {A B : Finset (Fin g × Bool)} {a b : Fin g × Bool}
    (ha : IsGeometricWhiteheadCut A a) (hb : IsGeometricWhiteheadCut B b)
    (Φ : MulAut (FreeGroup (Fin g))) {M : ℕ} (hM : roseNorm Φ = M)
    (hA_le : roseNorm (Φ.trans (whiteheadAut A a)) ≤ M)
    (hB_lt : roseNorm (Φ.trans (whiteheadAut B b)) < M) :
    ∃ (byp : List (GeometricCut g)) (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool),
      (∀ n ∈ geometricCutStepNorms (Φ.trans (whiteheadAut A a)) byp, n < M) ∧
      MulEquiv.OuterEquiv (applyGeometricCuts (Φ.trans (whiteheadAut A a)) byp)
        ((Φ.trans (whiteheadAut B b)).trans (signedPermAut σ ε)) := by
  have ha_cut := ((isGeometricWhiteheadCut_iff A a).mp ha).1
  have hb_cut := ((isGeometricWhiteheadCut_iff B b).mp hb).1
  have hsum : roseNorm (Φ.trans (whiteheadAut A a)) + roseNorm (Φ.trans (whiteheadAut B b)) <
      2 * roseNorm Φ := by omega
  rcases exists_overlapping_whitehead_cut_lt ha_cut hb_cut Φ hsum with
    hdisj_any | ⟨D, d, hD, hD_lt, hdA, hdB⟩
  · exact disjoint_any_orient_bypass ha hb hdisj_any Φ hM hA_le hB_lt
  · have hD_lt' : roseNorm (Φ.trans (whiteheadAut D d)) < M := hM ▸ hD_lt
    have hdAD : Disjoint A D ∨ Disjoint A (Dᶜ) ∨ Disjoint (Aᶜ) D ∨ Disjoint (Aᶜ) (Dᶜ) :=
      hdA.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (Or.inr (Or.inl h.symm)))
    have hdDB : Disjoint D B ∨ Disjoint D (Bᶜ) ∨ Disjoint (Dᶜ) B ∨ Disjoint (Dᶜ) (Bᶜ) :=
      hdB.elim Or.inl (Or.inr ∘ Or.inl)
    obtain ⟨byp₁, σ₁, ε₁, hlt₁, hoe₁⟩ :=
      disjoint_any_orient_bypass ha hD hdAD Φ hM hA_le hD_lt'
    obtain ⟨byp₂, σ₂, ε₂, hlt₂, hoe₂⟩ :=
      disjoint_any_orient_bypass hD hb hdDB Φ hM (Nat.le_of_lt hD_lt') hB_lt
    refine ⟨byp₁ ++ byp₂.map (mapCut σ₁ ε₁), σ₂.trans σ₁, fun i ↦ ε₂ i == ε₁ (σ₂ i), ?_, ?_⟩
    · intro n hn
      rw [geometricCutStepNorms_append, outerEquiv_geometricCutStepNorms hoe₁,
        geometricCutStepNorms_mapCut, List.mem_append] at hn
      exact hn.elim (hlt₁ n) (hlt₂ n)
    · rw [applyGeometricCuts_append]
      have hoe_mid := outerEquiv_applyGeometricCuts hoe₁ (byp₂.map (mapCut σ₁ ε₁))
      rw [applyGeometricCuts_mapCut] at hoe_mid
      have hoe₂_map := outerEquiv_trans_right hoe₂ (signedPermAut σ₁ ε₁)
      have hassoc : (((Φ.trans (whiteheadAut B b)).trans (signedPermAut σ₂ ε₂)).trans
          (signedPermAut σ₁ ε₁)) = (Φ.trans (whiteheadAut B b)).trans
            (signedPermAut (σ₂.trans σ₁) (fun i ↦ ε₂ i == ε₁ (σ₂ i))) := by
        rw [← signedPermAut_trans_signedPermAut]; rfl
      rw [hassoc] at hoe₂_map
      exact MulEquiv.outerEquiv_trans hoe_mid hoe₂_map

end WhiteheadPeakReduction

/-! ### 4. Greedy Rose-Norm Descent on $\mathrm{Aut}(F_g)$ -/

section GreedyRoseNormDescent

private def toGeometricCuts {g : ℕ} :
    ∀ (L : List (Finset (Fin g × Bool) × (Fin g × Bool))),
      (∀ p ∈ L, IsGeometricWhiteheadCut p.1 p.2) → List (GeometricCut g)
  | [], _ => []
  | p :: ps, h =>
      toGeometricCuts ps (fun q hq ↦ h q (List.mem_cons_of_mem p hq)) ++
        [⟨p, h p List.mem_cons_self⟩]

private lemma applyGeometricCuts_toGeometricCuts {g : ℕ} (Φ : MulAut (FreeGroup (Fin g))) :
    ∀ (L : List (Finset (Fin g × Bool) × (Fin g × Bool)))
      (hL : ∀ p ∈ L, IsGeometricWhiteheadCut p.1 p.2),
      applyGeometricCuts Φ (toGeometricCuts L hL) =
        (L.map fun p ↦ whiteheadAut p.1 p.2).prod * Φ
  | [], _ => by simp [toGeometricCuts]
  | p :: ps, hL => by
      dsimp only [toGeometricCuts]
      rw [applyGeometricCuts_append, applyGeometricCuts_cons, applyGeometricCuts_nil,
        applyGeometricCuts_toGeometricCuts Φ ps]
      have hmul : (((ps.map fun q ↦ whiteheadAut q.1 q.2).prod * Φ).trans (whiteheadAut p.1 p.2)) =
          whiteheadAut p.1 p.2 * ((ps.map fun q ↦ whiteheadAut q.1 q.2).prod * Φ) := rfl
      rw [applyGeometricCut_def, hmul, List.map_cons, List.prod_cons, mul_assoc]

private lemma exists_geometricCut_path_to_refl {g : ℕ} (hg : 2 ≤ g)
    (Φ : MulAut (FreeGroup (Fin g))) :
    ∃ cs : List (GeometricCut g),
      roseNorm (applyGeometricCuts Φ cs) = roseNorm (MulEquiv.refl (FreeGroup (Fin g))) := by
  obtain ⟨σ, ε, L, hL, hΦinv⟩ := exists_signedPermAut_mul_prod_whiteheadAut hg Φ⁻¹
  refine ⟨toGeometricCuts L hL, ?_⟩
  rw [← roseNorm_trans_signedPermAut (applyGeometricCuts Φ (toGeometricCuts L hL)) σ ε]
  have hcomp : (applyGeometricCuts Φ (toGeometricCuts L hL)).trans (signedPermAut σ ε) =
      MulEquiv.refl (FreeGroup (Fin g)) := by
    rw [applyGeometricCuts_toGeometricCuts]
    have hmul : (((L.map fun p ↦ whiteheadAut p.1 p.2).prod * Φ).trans (signedPermAut σ ε)) =
        (signedPermAut σ ε * (L.map fun p ↦ whiteheadAut p.1 p.2).prod) * Φ := by ext x; rfl
    rw [hmul, ← hΦinv, inv_mul_cancel]; rfl
  rw [hcomp]

private lemma exists_last_max_peak {g : ℕ} (M : ℕ) :
    ∀ (rest : List (GeometricCut g)) (Φ : MulAut (FreeGroup (Fin g))) (c₁ : GeometricCut g),
      roseNorm Φ ≤ M →
      (∀ n ∈ geometricCutStepNorms Φ (c₁ :: rest), n ≤ M) →
      roseNorm (applyGeometricCuts Φ (c₁ :: rest)) < M →
      1 ≤ (geometricCutStepNorms Φ (c₁ :: rest)).countP (· == M) →
      ∃ (pre : List (GeometricCut g)) (c_in c_out : GeometricCut g)
        (suf : List (GeometricCut g)),
        c₁ :: rest = pre ++ [c_in, c_out] ++ suf ∧
        roseNorm (applyGeometricCuts Φ pre) ≤ M ∧
        roseNorm (applyGeometricCut (applyGeometricCuts Φ pre) c_in) = M ∧
        roseNorm (applyGeometricCut (applyGeometricCut (applyGeometricCuts Φ pre) c_in) c_out) < M
  | [], Φ, c₁, _, _, hend, hcnt => by
      simp only [geometricCutStepNorms_cons, geometricCutStepNorms_nil, applyGeometricCuts_cons,
        applyGeometricCuts_nil] at hend hcnt
      have hneq : (roseNorm (applyGeometricCut Φ c₁) == M) = false :=
        beq_false_of_ne (ne_of_lt hend)
      simp [hneq] at hcnt
  | c₂ :: rs, Φ, c₁, hΦ, hle, hend, hcnt => by
      by_cases htail : (geometricCutStepNorms (applyGeometricCut Φ c₁) (c₂ :: rs)).countP
          (· == M) = 0
      · have hc₁_M : roseNorm (applyGeometricCut Φ c₁) = M := by
          rw [geometricCutStepNorms_cons, List.countP_cons, htail, zero_add] at hcnt
          by_contra hne; rw [beq_false_of_ne hne] at hcnt; simp at hcnt
        have hc₂_lt : roseNorm (applyGeometricCut (applyGeometricCut Φ c₁) c₂) < M := by
          have hmem : roseNorm (applyGeometricCut (applyGeometricCut Φ c₁) c₂) ∈
              geometricCutStepNorms (applyGeometricCut Φ c₁) (c₂ :: rs) := List.mem_cons_self
          have hle₂ := hle _ (List.mem_cons_of_mem _ hmem)
          have hne₂ : roseNorm (applyGeometricCut (applyGeometricCut Φ c₁) c₂) ≠ M :=
            fun h ↦ List.countP_eq_zero.mp htail _ hmem (beq_iff_eq.mpr h)
          omega
        exact ⟨[], c₁, c₂, rs, rfl, hΦ, hc₁_M, hc₂_lt⟩
      · obtain ⟨pre', c_in, c_out, suf, heq, hpre', hpeak', hout'⟩ :=
          exists_last_max_peak M rs (applyGeometricCut Φ c₁) c₂ (hle _ List.mem_cons_self)
            (fun n hn ↦ hle n (List.mem_cons_of_mem _ hn)) hend (by omega)
        exact ⟨c₁ :: pre', c_in, c_out, suf, by simp only [List.cons_append, heq],
          hpre', hpeak', hout'⟩

private lemma flatten_max_peaks {g : ℕ} (M : ℕ) :
    ∀ (k : ℕ) (Φ : MulAut (FreeGroup (Fin g))) (cs : List (GeometricCut g)),
      roseNorm Φ ≤ M →
      (∀ n ∈ geometricCutStepNorms Φ cs, n ≤ M) →
      roseNorm (applyGeometricCuts Φ cs) < M →
      (geometricCutStepNorms Φ cs).countP (· == M) = k →
      ∃ cs' : List (GeometricCut g),
        (∀ n ∈ geometricCutStepNorms Φ cs', n < M) ∧
        roseNorm (applyGeometricCuts Φ cs') = roseNorm (applyGeometricCuts Φ cs)
  | 0, _, cs, _, hle, _, hcnt0 =>
      ⟨cs, fun n hn ↦ lt_of_le_of_ne (hle n hn)
        (fun h ↦ by simpa [h] using List.countP_eq_zero.mp hcnt0 n hn), rfl⟩
  | k + 1, _, [], _, _, _, hcnt => by simp at hcnt
  | k + 1, Φ, c₁ :: rest, hΦ, hle, hend, hcnt => by
      obtain ⟨pre, c_in, c_out, suf, hsplit, hpre_le, hpeak_eq, hout_lt⟩ :=
        exists_last_max_peak M rest Φ c₁ hΦ hle hend (by omega)
      set Φ_prev := applyGeometricCuts Φ pre
      set Φ_peak := applyGeometricCut Φ_prev c_in
      have hprev_eq : Φ_peak.trans (whiteheadAut (invCut c_in).1.1 (invCut c_in).1.2) = Φ_prev := by
        dsimp only [Φ_peak, applyGeometricCut, invCut]
        rw [← whiteheadAut_symm_eq c_in.1.1 c_in.1.2]; ext z; simp
      obtain ⟨byp, σ, ε, hbyp_lt, hbyp_oe⟩ :=
        exists_whitehead_peak_bypass (invCut c_in).2 c_out.2 Φ_peak hpeak_eq
          (hprev_eq.symm ▸ hpre_le) hout_lt
      rw [hprev_eq] at hbyp_lt hbyp_oe
      let cs_mid := pre ++ byp ++ suf.map (mapCut σ ε)
      have hstep_old : geometricCutStepNorms Φ (c₁ :: rest) =
          geometricCutStepNorms Φ pre ++
            [roseNorm Φ_peak, roseNorm (applyGeometricCut Φ_peak c_out)] ++
            geometricCutStepNorms (applyGeometricCut Φ_peak c_out) suf := by
        rw [hsplit, geometricCutStepNorms_append, geometricCutStepNorms_append,
          applyGeometricCuts_append]; rfl
      have hstep_new : geometricCutStepNorms Φ cs_mid =
          geometricCutStepNorms Φ pre ++ geometricCutStepNorms Φ_prev byp ++
            geometricCutStepNorms (applyGeometricCut Φ_peak c_out) suf := by
        dsimp only [cs_mid]
        rw [geometricCutStepNorms_append, geometricCutStepNorms_append, applyGeometricCuts_append,
          outerEquiv_geometricCutStepNorms hbyp_oe, geometricCutStepNorms_mapCut]; rfl
      have hbyp_cnt0 : (geometricCutStepNorms Φ_prev byp).countP (· == M) = 0 :=
        List.countP_eq_zero.mpr fun n hn h ↦ ne_of_lt (hbyp_lt n hn) (beq_iff_eq.mp h)
      have hcnt_old : (geometricCutStepNorms Φ (c₁ :: rest)).countP (· == M) =
          (geometricCutStepNorms Φ pre).countP (· == M) + 1 +
            (geometricCutStepNorms (applyGeometricCut Φ_peak c_out) suf).countP (· == M) := by
        rw [hstep_old, List.countP_append, List.countP_append]
        have hp : (roseNorm Φ_peak == M) = true := beq_iff_eq.mpr hpeak_eq
        have ho : (roseNorm (applyGeometricCut Φ_peak c_out) == M) = false :=
          beq_false_of_ne (ne_of_lt hout_lt)
        simp [hp, ho]
      have hcnt_new : (geometricCutStepNorms Φ cs_mid).countP (· == M) = k := by
        rw [hstep_new, List.countP_append, List.countP_append, hbyp_cnt0]; omega
      have hle_new : ∀ n ∈ geometricCutStepNorms Φ cs_mid, n ≤ M := fun n hn ↦ by
        rw [hstep_new, List.mem_append, List.mem_append] at hn
        rcases hn with (hn₁ | hn₂) | hn₃
        · exact hle n (by rw [hstep_old, List.mem_append, List.mem_append]; exact .inl (.inl hn₁))
        · exact (hbyp_lt n hn₂).le
        · exact hle n (by rw [hstep_old, List.mem_append]; exact .inr hn₃)
      have hend_eq : roseNorm (applyGeometricCuts Φ cs_mid) =
          roseNorm (applyGeometricCuts Φ (c₁ :: rest)) := by
        dsimp only [cs_mid]
        rw [hsplit, applyGeometricCuts_append, applyGeometricCuts_append,
          applyGeometricCuts_append, applyGeometricCuts_append]
        have hoe_suf := outerEquiv_applyGeometricCuts hbyp_oe (suf.map (mapCut σ ε))
        rw [applyGeometricCuts_mapCut] at hoe_suf
        rw [outerEquiv_roseNorm_eq hoe_suf, roseNorm_trans_signedPermAut]; rfl
      obtain ⟨cs'', hlt'', hend''⟩ :=
        flatten_max_peaks M k Φ cs_mid hΦ hle_new (hend_eq ▸ hend) hcnt_new
      exact ⟨cs'', hlt'', hend''.trans hend_eq⟩

/-- **Whitehead's greedy `roseNorm`-descent theorem**: for $g \ge 2$ and every
$\Phi \in \mathrm{Aut}(F_g)$ whose `FreeGroup.roseNorm` strictly exceeds the minimal value
`roseNorm (MulEquiv.refl (FreeGroup (Fin g)))`, there exists a geometric Whitehead cut $(A, a)$
($2 \le |A| \le 2g - 2$) such that `roseNorm (Φ.trans (whiteheadAut A a)) < roseNorm Φ`. -/
theorem exists_geometricWhiteheadCut_roseNorm_lt {g : ℕ} (hg : 2 ≤ g)
    {Φ : MulAut (FreeGroup (Fin g))}
    (hgt : roseNorm (MulEquiv.refl (FreeGroup (Fin g))) < roseNorm Φ) :
    ∃ (A : Finset (Fin g × Bool)) (a : Fin g × Bool),
      IsGeometricWhiteheadCut A a ∧ roseNorm (Φ.trans (whiteheadAut A a)) < roseNorm Φ := by
  obtain ⟨L, hend_id⟩ := exists_geometricCut_path_to_refl hg Φ
  let M₀ := (geometricCutStepNorms Φ L).foldr max (roseNorm Φ)
  have hall_le_M₀ : ∀ n ∈ geometricCutStepNorms Φ L, n ≤ M₀ := by
    dsimp only [M₀]; induction geometricCutStepNorms Φ L with
    | nil => simp
    | cons y _ ih =>
      exact fun n hn ↦ (List.mem_cons.mp hn).elim (fun h ↦ h ▸ Nat.le_max_left n _)
        (fun hm ↦ le_trans (ih n hm) (Nat.le_max_right y _))
  suffices hdesc : ∀ (d : ℕ) (cs : List (GeometricCut g)),
      (∀ n ∈ geometricCutStepNorms Φ cs, n ≤ roseNorm Φ + d) →
      roseNorm (applyGeometricCuts Φ cs) = roseNorm (MulEquiv.refl (FreeGroup (Fin g))) →
      ∃ cs' : List (GeometricCut g),
        (∀ n ∈ geometricCutStepNorms Φ cs', n < roseNorm Φ) ∧
        roseNorm (applyGeometricCuts Φ cs') = roseNorm (MulEquiv.refl (FreeGroup (Fin g))) by
    obtain ⟨cs', hlt_all, hend'⟩ := hdesc (M₀ - roseNorm Φ) L
      (fun n hn ↦ by have := hall_le_M₀ n hn; omega) hend_id
    cases cs' with
    | nil => rw [applyGeometricCuts_nil] at hend'; omega
    | cons c _ => exact ⟨c.1.1, c.1.2, c.2, hlt_all _ List.mem_cons_self⟩
  intro d cs hle hend_cs
  induction d generalizing cs with
  | zero =>
    obtain ⟨cs', hlt', hend'⟩ := flatten_max_peaks (roseNorm Φ)
      ((geometricCutStepNorms Φ cs).countP (· == roseNorm Φ)) Φ cs le_rfl
      (fun n hn ↦ by simpa using hle n hn) (hend_cs ▸ hgt) rfl
    exact ⟨cs', hlt', hend'.trans hend_cs⟩
  | succ d ih =>
    set M := roseNorm Φ + (d + 1)
    obtain ⟨cs₁, hlt₁, hend₁⟩ := flatten_max_peaks M
      ((geometricCutStepNorms Φ cs).countP (· == M)) Φ cs (by omega) hle
      (by rw [hend_cs]; omega) rfl
    exact ih cs₁ (fun n hn ↦ by have := hlt₁ n hn; omega) (hend₁.trans hend_cs)

/-- Multiplicative phrasing of `FreeGroup.exists_geometricWhiteheadCut_roseNorm_lt` in
`MulAut (FreeGroup (Fin g))`: whenever $g \ge 2$ and `roseNorm (MulEquiv.refl _) < roseNorm Φ`,
there exists a geometric Whitehead cut $(A, a)$ satisfying
`roseNorm (whiteheadAut A a * Φ) < roseNorm Φ`. -/
theorem exists_geometricWhiteheadCut_roseNorm_mul_lt {g : ℕ} (hg : 2 ≤ g)
    {Φ : MulAut (FreeGroup (Fin g))}
    (hgt : roseNorm (MulEquiv.refl (FreeGroup (Fin g))) < roseNorm Φ) :
    ∃ (A : Finset (Fin g × Bool)) (a : Fin g × Bool),
      IsGeometricWhiteheadCut A a ∧ roseNorm (whiteheadAut A a * Φ) < roseNorm Φ := by
  obtain ⟨A, a, ha, hlt⟩ := exists_geometricWhiteheadCut_roseNorm_lt hg hgt
  have hmul : whiteheadAut A a * Φ = Φ.trans (whiteheadAut A a) := rfl
  exact ⟨A, a, ha, hmul ▸ hlt⟩

/-- Concrete genus-$3$ active witness for `FreeGroup.exists_whitehead_peak_bypass` at a nontrivial
peak $\Phi \in \mathrm{Aut}(F_3)$ of rose norm $48$. -/
theorem exists_nontrivial_whitehead_peak_bypass_fin_three :
    let Φ : MulAut (FreeGroup (Fin 3)) := whiteheadAut {(0, true), (1, true)} (0, true)
    let B : Finset (Fin 3 × Bool) := {(0, false), (1, true), (2, false)}
    let A : Finset (Fin 3 × Bool) := {(0, false), (1, true), (2, true)}
    let a : Fin 3 × Bool := (0, false)
    IsGeometricWhiteheadCut B a ∧ IsGeometricWhiteheadCut A a ∧
      roseNorm Φ = 48 ∧ roseNorm (Φ.trans (whiteheadAut B a)) ≤ 48 ∧
      roseNorm (Φ.trans (whiteheadAut A a)) < 48 ∧
      ∃ (byp : List (GeometricCut 3)) (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool),
        (∀ n ∈ geometricCutStepNorms (Φ.trans (whiteheadAut B a)) byp, n < 48) ∧
        MulEquiv.OuterEquiv (applyGeometricCuts (Φ.trans (whiteheadAut B a)) byp)
          ((Φ.trans (whiteheadAut A a)).trans (signedPermAut σ ε)) := by
  intro Φ B A a
  obtain ⟨hA, hB, _, hΦ, hAnorm, hBnorm, _, _, _, _⟩ := overlapping_cut_submodular_witness_fin_three
  have hBle : roseNorm (Φ.trans (whiteheadAut B a)) ≤ 48 := hBnorm.le
  have hAlt : roseNorm (Φ.trans (whiteheadAut A a)) < 48 := lt_of_eq_of_lt hAnorm (by decide)
  exact ⟨hB, hA, hΦ, hBle, hAlt, exists_whitehead_peak_bypass hB hA Φ hΦ hBle hAlt⟩

end GreedyRoseNormDescent

end FreeGroup

/-! ### 5. Outer Rose Norm and Greedy Descent on $\mathrm{Out}(F_g)$ -/

namespace MulAut.OutAut

section OuterRoseNorm

/-- **Outer weighted rose norm** on `MulAut.OutAut (FreeGroup (Fin g))`, descended from
`FreeGroup.roseNorm` modulo `MulAut.innerAut (FreeGroup (Fin g))`. -/
noncomputable def roseNorm {g : ℕ} (ψ : MulAut.OutAut (FreeGroup (Fin g))) : ℕ :=
  Quotient.liftOn' ψ FreeGroup.roseNorm fun Φ₁ Φ₂ h ↦
    FreeGroup.outerEquiv_roseNorm_eq
      ((MulEquiv.outerEquiv_iff_outAutMk_eq Φ₁ Φ₂).mpr (Quotient.sound h))

/-- Definitional formula for `MulAut.OutAut.roseNorm`. -/
theorem roseNorm_def {g : ℕ} (ψ : MulAut.OutAut (FreeGroup (Fin g))) :
    roseNorm ψ = Quotient.liftOn' ψ FreeGroup.roseNorm fun Φ₁ Φ₂ h ↦
      FreeGroup.outerEquiv_roseNorm_eq
        ((MulEquiv.outerEquiv_iff_outAutMk_eq Φ₁ Φ₂).mpr (Quotient.sound h)) := rfl

/-- Evaluating `MulAut.OutAut.roseNorm` on `QuotientGroup.mk Φ` recovers `FreeGroup.roseNorm Φ`. -/
@[simp, grind =] theorem roseNorm_mk {g : ℕ} (Φ : MulAut (FreeGroup (Fin g))) :
    roseNorm (QuotientGroup.mk Φ : MulAut.OutAut (FreeGroup (Fin g))) = FreeGroup.roseNorm Φ := rfl

/-- Evaluating `MulAut.OutAut.roseNorm` on `MulAut.outAutMk (FreeGroup (Fin g)) Φ` recovers
`FreeGroup.roseNorm Φ`. -/
@[grind =] theorem roseNorm_outAutMk {g : ℕ} (Φ : MulAut (FreeGroup (Fin g))) :
    roseNorm (MulAut.outAutMk (FreeGroup (Fin g)) Φ) = FreeGroup.roseNorm Φ := rfl

/-- Value of `MulAut.OutAut.roseNorm` at `1 : MulAut.OutAut (FreeGroup (Fin g))`. -/
@[simp, grind =] theorem roseNorm_one {g : ℕ} :
    roseNorm (1 : MulAut.OutAut (FreeGroup (Fin g))) =
      FreeGroup.roseWeight g * g + 2 * (FreeGroup.rosePairs g).card := by
  rw [← QuotientGroup.mk_one, roseNorm_mk]
  exact FreeGroup.roseNorm_refl g

/-- For $g \ge 2$, the identity outer automorphism minimizes `MulAut.OutAut.roseNorm` over
`MulAut.OutAut (FreeGroup (Fin g))`. -/
theorem roseNorm_one_le {g : ℕ} (hg : 2 ≤ g) (ψ : MulAut.OutAut (FreeGroup (Fin g))) :
    roseNorm (1 : MulAut.OutAut (FreeGroup (Fin g))) ≤ roseNorm ψ := by
  rcases QuotientGroup.mk_surjective ψ with ⟨Φ, rfl⟩
  rw [roseNorm_mk, roseNorm_one, ← FreeGroup.roseNorm_refl]
  exact FreeGroup.roseNorm_refl_le hg Φ

/-- For $g \ge 2$ and $\psi \in \mathrm{Out}(F_g)$, `roseNorm ψ ≤ roseNorm 1` holds if and only if
$\psi$ is the outer projection of `FreeGroup.signedPermAut σ ε`. -/
theorem roseNorm_le_one_iff {g : ℕ} (hg : 2 ≤ g) (ψ : MulAut.OutAut (FreeGroup (Fin g))) :
    roseNorm ψ ≤ roseNorm (1 : MulAut.OutAut (FreeGroup (Fin g))) ↔
      ∃ (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool),
        ψ = MulAut.outAutMk (FreeGroup (Fin g)) (FreeGroup.signedPermAut σ ε) := by
  rcases MulAut.outAutMk_surjective (FreeGroup (Fin g)) ψ with ⟨Φ, rfl⟩
  rw [roseNorm_outAutMk, roseNorm_one, ← FreeGroup.roseNorm_refl,
    FreeGroup.roseNorm_le_refl_iff hg Φ]
  refine ⟨fun ⟨σ, ε, u, hΦ⟩ ↦ ⟨σ, ε, ?_⟩, fun ⟨σ, ε, h⟩ ↦ ?_⟩
  · rw [hΦ]
    have hmul : (FreeGroup.signedPermAut σ ε).trans (MulAut.conj u) =
        MulAut.conj u * FreeGroup.signedPermAut σ ε := rfl
    rw [hmul, _root_.map_mul, MulAut.outAutMk_conj, one_mul]
  · obtain ⟨u, hu⟩ := MulAut.outAutMk_eq_iff.mp h.symm
    exact ⟨σ, ε, u, by ext x; simp only [MulEquiv.trans_apply, MulAut.conj_apply]; exact hu x⟩

/-- **Outer minimal-locus characterization**: for $g \ge 2$ and $\psi \in \mathrm{Out}(F_g)$,
`roseNorm ψ = roseNorm 1` holds if and only if $\psi$ is the outer projection of a
signed-permutation automorphism `FreeGroup.signedPermAut σ ε`. -/
theorem roseNorm_eq_one_iff {g : ℕ} (hg : 2 ≤ g) (ψ : MulAut.OutAut (FreeGroup (Fin g))) :
    roseNorm ψ = roseNorm (1 : MulAut.OutAut (FreeGroup (Fin g))) ↔
      ∃ (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool),
        ψ = MulAut.outAutMk (FreeGroup (Fin g)) (FreeGroup.signedPermAut σ ε) := by
  rw [← roseNorm_le_one_iff hg ψ]
  exact ⟨le_of_eq, fun hle ↦ le_antisymm hle (roseNorm_one_le hg ψ)⟩

/-- **Greedy outer rose-norm descent on $\mathrm{Out}(F_g)$**: for $g \ge 2$ and every
$\psi \in \mathrm{Out}(F_g)$ satisfying `roseNorm 1 < roseNorm ψ`, there exists a geometric
Whitehead cut $(A, a)$ ($2 \le |A| \le 2g - 2$) such that left multiplication by
`MulAut.outAutMk (FreeGroup (Fin g)) (FreeGroup.whiteheadAut A a)` strictly decreases
`MulAut.OutAut.roseNorm`. -/
theorem exists_geometricWhiteheadCut_roseNorm_lt {g : ℕ} (hg : 2 ≤ g)
    {ψ : MulAut.OutAut (FreeGroup (Fin g))}
    (hgt : roseNorm (1 : MulAut.OutAut (FreeGroup (Fin g))) < roseNorm ψ) :
    ∃ (A : Finset (Fin g × Bool)) (a : Fin g × Bool),
      FreeGroup.IsGeometricWhiteheadCut A a ∧
      roseNorm (MulAut.outAutMk (FreeGroup (Fin g)) (FreeGroup.whiteheadAut A a) * ψ) <
        roseNorm ψ := by
  rcases MulAut.outAutMk_surjective (FreeGroup (Fin g)) ψ with ⟨Φ, rfl⟩
  rw [roseNorm_outAutMk, roseNorm_one, ← FreeGroup.roseNorm_refl] at hgt
  obtain ⟨A, a, ha, hlt⟩ := FreeGroup.exists_geometricWhiteheadCut_roseNorm_mul_lt hg hgt
  refine ⟨A, a, ha, ?_⟩
  rwa [← _root_.map_mul, roseNorm_outAutMk, roseNorm_outAutMk]

/-- Positive nontrivial witness on `MulAut.OutAut (FreeGroup (Fin 2))`: the outer class of
`TauCeti.FreeGroup.generatorInversion` is distinct from `1` yet achieves the minimal outer rose
norm `roseNorm 1`. -/
theorem outAut_generatorInversion_fin_two_roseNorm_eq_one :
    let ψ : MulAut.OutAut (FreeGroup (Fin 2)) :=
      MulAut.outAutMk (FreeGroup (Fin 2)) TauCeti.FreeGroup.generatorInversion
    ψ ≠ 1 ∧ roseNorm ψ = roseNorm (1 : MulAut.OutAut (FreeGroup (Fin 2))) := by
  intro ψ
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : (1 : MulAut.OutAut (FreeGroup (Fin 2))) =
        MulAut.outAutMk (FreeGroup (Fin 2)) (1 : MulAut (FreeGroup (Fin 2))) := (map_one _).symm
    obtain ⟨u, hu⟩ := MulAut.outAutMk_eq_iff.mp (h.trans h1)
    have hexp := congrArg (FreeGroup.expSum (0 : Fin 2)) (hu (FreeGroup.of 0))
    simp [TauCeti.FreeGroup.generatorInversion_of] at hexp
  · rw [roseNorm_outAutMk, roseNorm_one, ← FreeGroup.roseNorm_refl]
    exact FreeGroup.roseNorm_generatorInversion_fin_two_eq_refl.2

/-- Negative and active-descent witness on `MulAut.OutAut (FreeGroup (Fin 2))`: the outer class of
`TauCeti.FreeGroup.nielsenMul (0 : Fin 2) 1 (by decide) 1` strictly exceeds `roseNorm 1` and admits
a geometric Whitehead cut strictly reducing its `MulAut.OutAut.roseNorm`. -/
theorem outAut_nielsenMul_fin_two_roseNorm_gt_one :
    let ψ : MulAut.OutAut (FreeGroup (Fin 2)) :=
      MulAut.outAutMk (FreeGroup (Fin 2))
        (TauCeti.FreeGroup.nielsenMul (0 : Fin 2) 1 (by decide) 1)
    roseNorm (1 : MulAut.OutAut (FreeGroup (Fin 2))) < roseNorm ψ ∧
      ∃ (A : Finset (Fin 2 × Bool)) (a : Fin 2 × Bool),
        FreeGroup.IsGeometricWhiteheadCut A a ∧
        roseNorm (MulAut.outAutMk (FreeGroup (Fin 2)) (FreeGroup.whiteheadAut A a) * ψ) <
          roseNorm ψ := by
  intro ψ
  have hgt : roseNorm (1 : MulAut.OutAut (FreeGroup (Fin 2))) < roseNorm ψ := by
    rw [roseNorm_outAutMk, roseNorm_one, ← FreeGroup.roseNorm_refl]
    exact FreeGroup.roseNorm_refl_lt_nielsenMul_fin_two
  exact ⟨hgt, exists_geometricWhiteheadCut_roseNorm_lt (by decide) hgt⟩

end OuterRoseNorm

end MulAut.OutAut
