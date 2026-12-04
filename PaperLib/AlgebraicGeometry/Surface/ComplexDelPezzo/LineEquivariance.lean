module

public import PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.MultiplicityVanishing

import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Geometry.Manifold.Connected

/-!
# Intrinsic Lines and Weyl-Group Equivariance on Complex Del Pezzo Surfaces

For $0 \le r \le 8$ and a configuration
$p : \mathrm{Fin}\,r \hookrightarrow \mathbb{P}^2(\mathbb{C})$ in del Pezzo general position, this
module defines the intrinsic geometric $(-1)$-curves `AlgebraicGeometry.delPezzoLine hr8 hgp ℓ`
($\ell \in \mathcal{E}(r)$) on `AlgebraicGeometry.ComplexPlaneBlowup pts` and establishes their
equivariance under configuration congruences, projective linear automorphisms, base-point
permutations, framed quadratic Cremona biholomorphisms, and arbitrary Weyl-group words
`AlgebraicGeometry.weylWordBlowupEquiv`.

## Main declarations

* `AlgebraicGeometry.delPezzoLine`, `AlgebraicGeometry.delPezzoLine_exceptional`,
  `AlgebraicGeometry.delPezzoLine_of_not_isDelPezzoMinusOne`,
  `AlgebraicGeometry.delPezzoLine_eq_closure_of_mem`, `AlgebraicGeometry.isClosed_delPezzoLine`,
  `AlgebraicGeometry.mem_delPezzoLine_of_not_mem_range`,
  `AlgebraicGeometry.mem_delPezzoLine_hyperplane_sub_two_of_not_mem_range`:
  intrinsic geometric lines $L(\ell) \subseteq \mathrm{Bl}_p(\mathbb{P}^2(\mathbb{C}))$.
* `AlgebraicGeometry.exists_root_near_of_aeval_zero_X_ne_zero`:
  local complex perturbation lemma for roots of a two-variable polynomial $H(t, z)$ with
  $H(0, u) = 0$ and $H(0, Z) \ne 0$, proved via the maximum modulus principle.
* `AlgebraicGeometry.image_delPezzoLine_complexPlaneBlowupCongr`,
  `AlgebraicGeometry.image_delPezzoLine_complexPlaneBlowupLinear`,
  `AlgebraicGeometry.image_delPezzoLine_complexPlaneBlowupPerm`,
  `AlgebraicGeometry.image_delPezzoLine_cremonaBlowupEquiv`,
  `AlgebraicGeometry.image_delPezzoLine_weylWordBlowupEquiv`:
  functoriality and Weyl-group equivariance of geometric lines.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold OnePoint LinearAlgebra.Projectivization

namespace AlgebraicGeometry

local notation "ℂ²" => Fin 2 → ℂ
local notation "ℂ³" => Fin 3 → ℂ
local notation "ℙ²" => ℙ ℂ (Fin 3 → ℂ)
local notation "𝓘₂" => 𝓘(ℂ, Fin 2 → ℂ)

/-! ### 1. Intrinsic Geometric Lines -/

section IntrinsicLines

private lemma continuous_mvEval_fin2 (H : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun z : ℂ² ↦ MvPolynomial.eval z H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [continuous_const]
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply k)

private lemma continuous_mvEval_fin3 (F : MvPolynomial (Fin 3) ℂ) :
    Continuous (fun v : ℂ³ ↦ MvPolynomial.eval v F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [continuous_const]
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply k)

private lemma isClosed_projPolyVanishes {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) : IsClosed {q : ℙ² | projPolyVanishes F q} := by
  let V0 := {v : ℂ³ // v ≠ 0}
  have : Nonempty V0 := ⟨⟨![1, 0, 0], by simp⟩⟩
  have hq : IsOpenQuotientMap (Projectivization.mk' ℂ (V := ℂ³)) :=
    Projectivization.isOpenQuotientMap_mk'
  rw [← hq.isQuotientMap.isClosed_preimage]
  have hpre : Projectivization.mk' ℂ ⁻¹' {q : ℙ² | projPolyVanishes F q} =
      {v : V0 | MvPolynomial.eval v.1 F = 0} := by
    ext v
    exact projPolyVanishes_mk_iff_of_isHomogeneous hF v.1 v.2
  rw [hpre]
  exact isClosed_eq ((continuous_mvEval_fin3 F).comp continuous_subtype_val) continuous_const

/-- Intrinsic geometric $(-1)$-curve $L(\ell) \subseteq \mathrm{Bl}_{\mathrm{pts}}(\mathbb{P}^2)$
associated to $\ell \in \mathbb{I}_{1, r}$ ($r \le 8$): `exceptionalCurve pts i` for $\ell = E_i$,
the strict-transform closure of $\{F_\ell = 0\} \setminus \mathrm{range}(\mathrm{pts})$ for
$\ell \in \mathcal{E}(r)$ with $\ell_1 \ge 1$, and $\varnothing$ otherwise. -/
noncomputable def delPezzoLine {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (ℓ : ℤ × (Fin r → ℤ)) :
    Set (ComplexPlaneBlowup pts) := by
  classical
  exact if hE : ∃ i : Fin r, ℓ = delPezzoExceptional r i then
    exceptionalCurve pts hE.choose
  else if hℓ : IsDelPezzoMinusOne r ℓ then
    have hd1 : 1 ≤ ℓ.1 := by
      have h0 := (degree_bounds_of_isDelPezzoMinusOne hr8 hℓ).1
      rcases eq_or_lt_of_le h0 with hzero | hpos
      · exact (hE (exists_eq_delPezzoExceptional_of_fst_eq_zero hℓ hzero.symm)).elim
      · omega
    closure {x : ComplexPlaneBlowup pts |
      x.blowdown ∉ Set.range pts ∧
        projPolyVanishes (delPezzoLinePoly hr8 hgp hℓ hd1) x.blowdown}
  else ∅

/-- On an exceptional class $E_i$, `delPezzoLine` equals `exceptionalCurve pts i`. -/
@[simp, grind =] theorem delPezzoLine_exceptional {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (i : Fin r) :
    delPezzoLine hr8 hgp (delPezzoExceptional r i) = exceptionalCurve pts i := by
  classical
  have hE : ∃ j : Fin r, delPezzoExceptional r i = delPezzoExceptional r j := ⟨i, rfl⟩
  dsimp [delPezzoLine]
  rw [dite_eq_left hE]
  have hij : hE.choose = i := by
    have h := congr_fun (congrArg Prod.snd hE.choose_spec) i
    simp only [delPezzoExceptional_snd, Pi.single_apply, ↓reduceIte] at h
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at h; norm_num at h
  rw [hij]

/-- Outside $\mathcal{E}(r)$, `delPezzoLine` is empty. -/
theorem delPezzoLine_of_not_isDelPezzoMinusOne {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) {ℓ : ℤ × (Fin r → ℤ)}
    (hℓ : ¬ IsDelPezzoMinusOne r ℓ) : delPezzoLine hr8 hgp ℓ = ∅ := by
  classical
  have hnotE : ¬ ∃ i : Fin r, ℓ = delPezzoExceptional r i := by
    rintro ⟨i, rfl⟩; exact hℓ (isDelPezzoMinusOne_exceptional r i)
  dsimp [delPezzoLine]
  rw [dite_eq_right hnotE, dite_eq_right hℓ]

/-- Any nonzero $F \in V_{\mathrm{pts}}(\ell_1, -\ell_2)$ ($\ell \in \mathcal{E}(r)$,
$\ell_1 \ge 1$) cuts out `delPezzoLine hr8 hgp ℓ` as the closure of its vanishing locus off
`Set.range pts`. -/
theorem delPezzoLine_eq_closure_of_mem {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) {ℓ : ℤ × (Fin r → ℤ)}
    (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1) {F : MvPolynomial (Fin 3) ℂ}
    (hF : F ∈ polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat)) (hF0 : F ≠ 0) :
    delPezzoLine hr8 hgp ℓ =
      closure {x : ComplexPlaneBlowup pts |
        x.blowdown ∉ Set.range pts ∧ projPolyVanishes F x.blowdown} := by
  classical
  have hnotE : ¬ ∃ i : Fin r, ℓ = delPezzoExceptional r i := by
    rintro ⟨i, rfl⟩; simp at hd1
  dsimp [delPezzoLine]
  rw [dite_eq_right hnotE, dite_eq_left hℓ]
  obtain ⟨c, hc0, hc_eq⟩ := exists_smul_eq_of_mem_polyMultiplicitySpace_minusOne hr8 hgp hℓ hd1
    (delPezzoLinePoly_mem hr8 hgp hℓ hd1) (delPezzoLinePoly_ne_zero hr8 hgp hℓ hd1) hF hF0
  congr 1; ext x
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  rw [← hc_eq, projPolyVanishes_def, projPolyVanishes_def]
  refine forall_congr' fun v ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, mul_eq_zero, or_iff_right hc0]

/-- Every geometric line `delPezzoLine hr8 hgp ℓ` is a closed subset of
`ComplexPlaneBlowup pts`. -/
theorem isClosed_delPezzoLine {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (ℓ : ℤ × (Fin r → ℤ)) :
    IsClosed (delPezzoLine hr8 hgp ℓ) := by
  classical
  dsimp [delPezzoLine]
  split_ifs
  · exact isClosed_exceptionalCurve pts _
  · exact isClosed_closure
  · exact isClosed_empty

/-- Away from `Set.range pts`, membership in `delPezzoLine hr8 hgp ℓ` ($\ell_1 \ge 1$) is
equivalent to vanishing of any nonzero $F \in V_{\mathrm{pts}}(\ell_1, -\ell_2)$. -/
theorem mem_delPezzoLine_of_not_mem_range {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) {ℓ : ℤ × (Fin r → ℤ)}
    (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1) {F : MvPolynomial (Fin 3) ℂ}
    (hF : F ∈ polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat)) (hF0 : F ≠ 0)
    {x : ComplexPlaneBlowup pts} (hx : x.blowdown ∉ Set.range pts) :
    x ∈ delPezzoLine hr8 hgp ℓ ↔ projPolyVanishes F x.blowdown := by
  rw [delPezzoLine_eq_closure_of_mem hr8 hgp hℓ hd1 hF hF0]
  constructor
  · intro hcl
    have hcl_van : IsClosed {y : ComplexPlaneBlowup pts | projPolyVanishes F y.blowdown} :=
      (isClosed_projPolyVanishes (mem_polyMultiplicitySpace_iff.mp hF).1).preimage
        contMDiff_blowdown.continuous
    exact closure_minimal (by rintro _ ⟨_, h⟩; exact h) hcl_van hcl
  · exact fun hvan ↦ subset_closure ⟨hx, hvan⟩

/-- Away from `Set.range pts`, the line $L(H - E_i - E_j)$ ($i \ne j$) coincides with the
projective line `projJoiningLine (pts i) (pts j)`. -/
theorem mem_delPezzoLine_hyperplane_sub_two_of_not_mem_range {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) {i j : Fin r} (hij : i ≠ j)
    {x : ComplexPlaneBlowup pts} (hx : x.blowdown ∉ Set.range pts) :
    x ∈ delPezzoLine hr8 hgp
        (delPezzoHyperplane r - delPezzoExceptional r i - delPezzoExceptional r j) ↔
      projOrthogonal x.blowdown (projJoiningLine (pts i) (pts j) (pts.injective.ne hij)) := by
  let L := projJoiningLine (pts i) (pts j) (pts.injective.ne hij)
  let F : MvPolynomial (Fin 3) ℂ := ∑ k : Fin 3, MvPolynomial.C (L.rep k) * MvPolynomial.X k
  have hF_hom : F.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ (MvPolynomial.isHomogeneous_X ℂ k).C_mul _
  have hF_eval : ∀ v : ℂ³, MvPolynomial.eval v F = projDot v L.rep := fun v ↦ by
    dsimp [F]; rw [map_sum, Fin.sum_univ_three]
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, projDot_def]; ring
  have hF_van : ∀ p : ℙ², projPolyVanishes F p ↔ projOrthogonal p L := fun p ↦ by
    rw [projPolyVanishes_iff_eval_rep hF_hom, hF_eval, projOrthogonal_def]
  have hF0 : F ≠ 0 := fun h0 ↦ L.rep_ne_zero (funext fun k ↦ by
    have hk := congrArg (MvPolynomial.eval (Pi.single k 1)) h0
    rw [map_zero, hF_eval, projDot_def] at hk; fin_cases k <;> simpa using hk)
  let ℓ := delPezzoHyperplane r - delPezzoExceptional r i - delPezzoExceptional r j
  have hℓ : IsDelPezzoMinusOne r ℓ := by
    rw [isDelPezzoMinusOne_iff]
    refine ⟨?_, ?_⟩
    · simp only [ℓ, map_sub, LinearMap.sub_apply, delPezzoForm_hyperplane_self,
        delPezzoForm_hyperplane_exceptional, delPezzoForm_exceptional_hyperplane,
        delPezzoForm_exceptional_exceptional, hij, hij.symm, ↓reduceIte]; norm_num
    · have hH : delPezzoForm r (delPezzoCanonical r) (delPezzoHyperplane r) = -3 := by
        simp [delPezzoForm_apply]
      simp only [ℓ, map_sub, hH, (isDelPezzoMinusOne_exceptional r i).2,
        (isDelPezzoMinusOne_exceptional r j).2]; norm_num
  have hF_mem : F ∈ polyMultiplicitySpace pts ℓ.1.toNat (fun k ↦ (-ℓ.2 k).toNat) := by
    rw [mem_polyMultiplicitySpace_iff]
    have hd1 : ℓ.1.toNat = 1 := by simp [ℓ]
    refine ⟨hd1.symm ▸ hF_hom, fun k ↦ ?_⟩
    have hmk : (-ℓ.2 k).toNat = if k = i ∨ k = j then 1 else 0 := by
      simp only [ℓ, Prod.snd_sub, delPezzoHyperplane_snd, delPezzoExceptional_snd, Pi.sub_apply,
        Pi.zero_apply, Pi.single_apply]
      by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij, hij.symm]
    rw [hmk]; split_ifs with hk
    · rw [hasProjMultiplicityAtLeast_one_iff, hF_van]
      rcases hk with hki | hkj
      · rw [hki]; exact projOrthogonal_left_projJoiningLine (pts i) (pts j) (pts.injective.ne hij)
      · rw [hkj]; exact projOrthogonal_right_projJoiningLine (pts i) (pts j) (pts.injective.ne hij)
    · exact hasProjMultiplicityAtLeast_zero_right F (pts k)
  rw [mem_delPezzoLine_of_not_mem_range hr8 hgp hℓ (by simp [ℓ]) hF_mem hF0 hx, hF_van]

end IntrinsicLines

/-! ### 2. Perturbation Root Lemma and Torus Density -/

section PerturbationAndDensity

/-- If $H \in \mathbb{C}[T, Z]$ vanishes at $(0, u)$ and $H(0, Z) \ne 0$, then for every
$\varepsilon > 0$ there exist $t \ne 0$ and $z \in \mathbb{C}$ with $\|t\| < \varepsilon$,
$\|z - u\| < \varepsilon$, and $H(t, z) = 0$. -/
theorem exists_root_near_of_aeval_zero_X_ne_zero {H : MvPolynomial (Fin 2) ℂ} {u : ℂ}
    (hu : MvPolynomial.eval ![0, u] H = 0)
    (hH : MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℂ) H ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t z : ℂ, t ≠ 0 ∧ ‖t‖ < ε ∧ ‖z - u‖ < ε ∧ MvPolynomial.eval ![t, z] H = 0 := by
  let P : Polynomial ℂ := MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℂ) H
  have hP_eval : ∀ z : ℂ, P.eval z = MvPolynomial.eval ![0, z] H := fun z ↦ by
    have hcomp := MvPolynomial.comp_aeval_apply
      (![0, Polynomial.X] : Fin 2 → Polynomial ℂ) (Polynomial.aeval z) H
    have heq : (fun i : Fin 2 ↦ Polynomial.aeval z
        ((![0, Polynomial.X] : Fin 2 → Polynomial ℂ) i)) = ![0, z] := by
      ext i; fin_cases i <;> simp
    rw [heq, MvPolynomial.aeval_eq_eval] at hcomp
    simpa [P, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hcomp
  let R : Finset ℂ := (P.roots.toFinset).erase u
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_no_root⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∀ z : ℂ, z ≠ u → ‖z - u‖ ≤ δ → P.eval z ≠ 0 := by
    by_cases hR : R.Nonempty
    · obtain ⟨w, hwR, hw_min⟩ := Finset.exists_min_image R (fun z ↦ ‖z - u‖) hR
      have hw_pos : 0 < ‖w - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hwR).1)
      refine ⟨min (ε / 2) (‖w - u‖ / 2), lt_min (half_pos hε) (half_pos hw_pos),
        (min_le_left _ _).trans_lt (half_lt_self hε), fun z hzu hz hPz ↦ ?_⟩
      have hle := hw_min z (Finset.mem_erase.mpr
        ⟨hzu, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hH).mpr hPz)⟩)
      linarith [min_le_right (ε / 2) (‖w - u‖ / 2)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      refine ⟨ε / 2, half_pos hε, half_lt_self hε, fun z hzu _ hPz ↦ ?_⟩
      have hzR : z ∈ R := Finset.mem_erase.mpr
        ⟨hzu, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hH).mpr hPz)⟩
      rw [hR] at hzR; exact Finset.notMem_empty z hzR
  have hS_ne : (Metric.sphere u δ).Nonempty := ⟨u + (δ : ℂ), by simp [abs_of_pos hδ_pos]⟩
  have hP_cont : Continuous (fun z : ℂ ↦ P.eval z) := by
    rw [show (fun z : ℂ ↦ P.eval z) = fun z : ℂ ↦ MvPolynomial.eval ![0, z] H from funext hP_eval]
    exact (continuous_mvEval_fin2 H).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id])
  obtain ⟨z₀, hz₀S, hz₀_min⟩ := (isCompact_sphere u δ).exists_isMinOn hS_ne
    (f := fun z ↦ ‖P.eval z‖) hP_cont.norm.continuousOn
  have hc_pos : 0 < ‖P.eval z₀‖ := norm_pos_iff.mpr (hδ_no_root z₀
    (fun h ↦ by subst h; simp at hz₀S; linarith)
    (by rw [Metric.mem_sphere, dist_eq_norm] at hz₀S; exact hz₀S.le))
  set c := ‖P.eval z₀‖
  let B : ℝ := ‖u‖ + δ + 1
  have hB_ge1 : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg u]
  let M : ℝ := ∑ s ∈ H.support, ‖H.coeff s‖ * B ^ (s 1)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun s _ ↦
    mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _)
  have hdiff : ∀ t z : ℂ, ‖t‖ ≤ 1 → ‖z - u‖ ≤ δ →
      ‖MvPolynomial.eval ![t, z] H - P.eval z‖ ≤ M * ‖t‖ := fun t z ht1 hzu ↦ by
    have hzB : ‖z‖ ≤ B := by
      have h1 : ‖z‖ ≤ ‖z - u‖ + ‖u‖ := by simpa [sub_add_cancel] using norm_add_le (z - u) u
      dsimp [B]; linarith
    rw [hP_eval z]
    conv_lhs => rw [H.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hmon : ∀ a b : ℂ, MvPolynomial.eval ![a, b] (MvPolynomial.monomial s (H.coeff s)) =
        H.coeff s * (a ^ s 0 * b ^ s 1) := fun a b ↦ by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]; rfl
    rw [hmon t z, hmon 0 z]
    by_cases hs0 : s 0 = 0
    · simp only [hs0, pow_zero, one_mul, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _)) (norm_nonneg _)
    · rw [zero_pow hs0, zero_mul, mul_zero, sub_zero, norm_mul, norm_mul, norm_pow, norm_pow]
      have ht_pow : ‖t‖ ^ (s 0) ≤ ‖t‖ := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs0
        rw [hk, pow_succ]
        exact mul_le_of_le_one_left (norm_nonneg t) (pow_le_one₀ (norm_nonneg t) ht1)
      have hz_pow : ‖z‖ ^ (s 1) ≤ B ^ (s 1) := pow_le_pow_left₀ (norm_nonneg z) hzB _
      calc ‖H.coeff s‖ * (‖t‖ ^ s 0 * ‖z‖ ^ s 1)
          = ‖H.coeff s‖ * ‖z‖ ^ s 1 * ‖t‖ ^ s 0 := by ring
        _ ≤ ‖H.coeff s‖ * B ^ s 1 * ‖t‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz_pow (norm_nonneg _)) ht_pow
              (pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _))
  let t₀ : ℝ := min (min 1 (ε / 2)) (c / (2 * (M + 1)))
  have ht₀_pos : 0 < t₀ := lt_min (lt_min one_pos (half_pos hε)) (div_pos hc_pos (by linarith))
  have ht₀_le1 : t₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have ht₀_lt_eps : t₀ < ε :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  have hMt₀ : M * t₀ < c / 2 := by
    have h2 : M * t₀ ≤ M * (c / (2 * (M + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nn
    have h3 : M * (c / (2 * (M + 1))) < (M + 1) * (c / (2 * (M + 1))) :=
      mul_lt_mul_of_pos_right (by linarith) (div_pos hc_pos (by linarith))
    have h4 : (M + 1) * (c / (2 * (M + 1))) = c / 2 := by field_simp
    linarith
  let t : ℂ := (t₀ : ℂ)
  have ht_norm : ‖t‖ = t₀ := by simp [t, Real.norm_of_nonneg ht₀_pos.le]
  have ht_ne : t ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀_pos.ne'
  refine ⟨t, ?_⟩
  by_contra! hall
  have hne_ball : ∀ z ∈ Metric.closedBall u δ, MvPolynomial.eval ![t, z] H ≠ 0 := fun z hz ↦ by
    have hzu : ‖z - u‖ ≤ δ := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
    exact hall z ht_ne (ht_norm.symm ▸ ht₀_lt_eps) (hzu.trans_lt hδ_lt)
  let Q : ℂ → ℂ := fun z ↦ MvPolynomial.eval ![t, z] H
  have hQ_diff : Differentiable ℂ Q := by
    suffices ∀ F : MvPolynomial (Fin 2) ℂ, Differentiable ℂ fun z : ℂ ↦ MvPolynomial.eval ![t, z] F
      from this H
    intro F
    induction F using MvPolynomial.induction_on with
    | C a => simp [differentiable_const]
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p k hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      fin_cases k <;> [exact hp.mul (differentiable_const t); exact hp.mul differentiable_id]
  let g : ℂ → ℂ := fun z ↦ (Q z)⁻¹
  have hg_diff : DiffContOnCl ℂ g (Metric.ball u δ) := by
    have hdiff_on : DifferentiableOn ℂ g (Metric.closedBall u δ) :=
      fun z hz ↦ (hQ_diff.differentiableAt.inv (hne_ball z hz)).differentiableWithinAt
    refine ⟨hdiff_on.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball u hδ_pos.ne']; exact hdiff_on.continuousOn
  have hbd : ∀ z ∈ frontier (Metric.ball u δ), ‖g z‖ ≤ (c / 2)⁻¹ := fun z hz ↦ by
    have hzS : z ∈ Metric.sphere u δ := Metric.frontier_ball_subset_sphere hz
    have hzu : ‖z - u‖ ≤ δ := by rw [Metric.mem_sphere, dist_eq_norm] at hzS; exact hzS.le
    have hPz : c ≤ ‖P.eval z‖ := hz₀_min hzS
    have hd := hdiff t z (ht_norm.symm ▸ ht₀_le1) hzu
    rw [ht_norm] at hd
    have hQz_ge : c / 2 ≤ ‖Q z‖ := by
      have htri : ‖P.eval z‖ ≤ ‖Q z‖ + ‖Q z - P.eval z‖ := by
        simpa [sub_eq_add_neg, add_assoc] using norm_sub_le (Q z) (Q z - P.eval z)
      linarith
    rw [show ‖g z‖ = ‖Q z‖⁻¹ from norm_inv (Q z)]
    exact inv_anti₀ (half_pos hc_pos) hQz_ge
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hg_diff hbd
    (by rw [closure_ball u hδ_pos.ne']; exact Metric.mem_closedBall_self hδ_pos.le)
  have hQu_lt : ‖Q u‖ < c / 2 := by
    have hd := hdiff t u (ht_norm.symm ▸ ht₀_le1) (by simp [hδ_pos.le])
    rw [hP_eval u, hu, sub_zero, ht_norm] at hd; exact hd.trans_lt hMt₀
  have hQu_pos : 0 < ‖Q u‖ := norm_pos_iff.mpr (hne_ball u (Metric.mem_closedBall_self hδ_pos.le))
  rw [show ‖g u‖ = ‖Q u‖⁻¹ from norm_inv (Q u)] at hmax
  linarith [inv_strictAnti₀ hQu_pos hQu_lt]

private lemma dense_sdiff_finite_of_closedEmbedding_onePoint {X : Type*} [TopologicalSpace X]
    {f : OnePoint ℂ → X} (hf : Topology.IsClosedEmbedding f) {B : Set X} (hB : B.Finite) :
    Set.range f ⊆ closure (Set.range f \ B) := by
  have hpre : (f ⁻¹' B).Finite := hB.preimage hf.injective.injOn
  have hdense : Dense (f ⁻¹' B)ᶜ := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨t, htU⟩
    let V : TopologicalSpace.Opens (OnePoint ℂ) := ⟨U, hUo⟩
    have : Nonempty V := ⟨⟨t, htU⟩⟩
    have hinfV : Infinite V := TauCeti.infinite_of_nontrivial_model (E := ℂ) (X := V)
    have hinf : U.Infinite := Set.infinite_coe_iff.mp hinfV
    obtain ⟨w, hwU, hwB⟩ := hinf.exists_notMem_finite hpre
    exact ⟨w, hwU, hwB⟩
  rintro _ ⟨t, rfl⟩
  have h2 := image_closure_subset_closure_image hf.continuous ⟨t, hdense t, rfl⟩
  refine closure_mono (fun y hy ↦ ?_) h2
  rcases hy with ⟨s, hs, rfl⟩
  exact ⟨⟨s, rfl⟩, hs⟩

private lemma fin3_exhaust {k m n : Fin 3} (hmk : m ≠ k) (hnk : n ≠ k) (hmn : m ≠ n) (i : Fin 3) :
    i = k ∨ i = m ∨ i = n := by
  revert k m n i; decide

private lemma fin3_succAbove_spec (k : Fin 3) :
    k ≠ k.succAbove 0 ∧ k ≠ k.succAbove 1 ∧ k.succAbove 0 ≠ k.succAbove 1 ∧
      ∀ i : Fin 3, i = k ∨ i = k.succAbove 0 ∨ i = k.succAbove 1 := by
  revert k; decide

private lemma aeval_zero_X_ne_zero_of_not_dvd_X {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF_hom : F.IsHomogeneous d) {k : Fin 3} (hndvd : ¬ MvPolynomial.X k ∣ F) :
    MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℂ)
      (MvPolynomial.aeval (fun i : Fin 3 ↦
        if i = k then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)
        else if i = k.succAbove 0 then MvPolynomial.X 1 else 1) F) ≠ 0 := by
  obtain ⟨hka, hkb, hab, htri⟩ := fin3_succAbove_spec k
  set a : Fin 3 := k.succAbove 0
  set b : Fin 3 := k.succAbove 1
  have huniv : (Finset.univ : Finset (Fin 3)) = {k, a, b} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact htri i
  intro h0
  have hcomp := MvPolynomial.comp_aeval_apply (fun i : Fin 3 ↦
    if i = k then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)
    else if i = a then MvPolynomial.X 1 else 1)
    (MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℂ)) F
  have heq : (fun i : Fin 3 ↦ MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℂ)
      (if i = k then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)
       else if i = a then MvPolynomial.X 1 else 1)) =
      fun i : Fin 3 ↦ if i = k then 0 else if i = a then Polynomial.X else 1 := by
    ext i; by_cases hik : i = k <;> by_cases hia : i = a <;> simp [hik, hia, hka.symm]
  have hP0 : MvPolynomial.aeval
      (fun i : Fin 3 ↦ if i = k then (0 : Polynomial ℂ)
        else if i = a then Polynomial.X else 1) F = 0 := by
    simpa [heq] using hcomp.symm.trans h0
  have hdeg : ∀ u ∈ F.support, u k + u a + u b = d := fun u hu ↦ by
    have hd : u.degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hF_hom (MvPolynomial.mem_support_iff.mp hu)
    rw [Finsupp.degree_eq_sum, huniv, Finset.sum_insert (by simp [hka, hkb]),
      Finset.sum_insert (by simp [hab]), Finset.sum_singleton] at hd
    omega
  have hsk_pos : ∀ s ∈ F.support, 1 ≤ s k := fun s hs ↦ by
    by_contra! hs0
    have hsk0 : s k = 0 := by omega
    have hcoeff := congrArg (Polynomial.lcoeff ℂ (s a)) hP0
    rw [map_zero, F.as_sum, map_sum, map_sum] at hcoeff
    have hterm : ∀ t ∈ F.support,
        (Polynomial.lcoeff ℂ (s a)) (MvPolynomial.aeval (fun i : Fin 3 ↦
          if i = k then (0 : Polynomial ℂ) else if i = a then Polynomial.X else 1)
          (MvPolynomial.monomial t (F.coeff t))) =
          if t = s then F.coeff s else 0 := fun t ht ↦ by
      rw [Polynomial.lcoeff_apply, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (by simp), huniv, Finset.prod_insert (by simp [hka, hkb]),
        Finset.prod_insert (by simp [hab]), Finset.prod_singleton]
      simp only [↓reduceIte, hka.symm, hkb.symm, hab.symm, one_pow, mul_one]
      by_cases htk : t k = 0
      · rw [htk, pow_zero, one_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hds := hdeg s hs; have hdt := hdeg t ht
        by_cases hts : t = s
        · subst hts; simp
        · have hta : t a ≠ s a := fun hta_eq ↦ hts (Finsupp.ext fun i ↦ by
            rcases htri i with rfl | rfl | rfl <;> omega)
          simp [hts, hta.symm]
      · have hts : t ≠ s := fun h ↦ htk (h ▸ hsk0)
        rw [zero_pow htk, zero_mul, mul_zero, Polynomial.coeff_zero, ite_eq_right hts]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hs] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hs hcoeff
  refine hndvd ⟨∑ s ∈ F.support, MvPolynomial.monomial (s - Finsupp.single k 1) (F.coeff s), ?_⟩
  rw [Finset.mul_sum]; conv_lhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    show Finsupp.single k 1 + (s - Finsupp.single k 1) = s by
      ext i; have := hsk_pos s hs
      by_cases hik : i = k
      · simp [hik]; omega
      · simp [hik]]

private lemma closure_inter_coordTorus_eq {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1)
    (hd1' : 1 ≤ (delPezzoCremonaEquiv r hr3 ℓ).1)
    {F : MvPolynomial (Fin 3) ℂ}
    (hF : F ∈ polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat)) (hF0 : F ≠ 0) :
    closure {x : ComplexPlaneBlowup pts |
        x.blowdown ∉ Set.range pts ∧ IsInCoordTorus x.blowdown ∧ projPolyVanishes F x.blowdown} =
      delPezzoLine hr8 hgp ℓ := by
  rw [delPezzoLine_eq_closure_of_mem hr8 hgp hℓ hd1 hF hF0]
  refine le_antisymm (closure_mono fun _ h ↦ ⟨h.1, h.2.2⟩) (closure_minimal ?_ isClosed_closure)
  rintro x ⟨hx_not, hx_van⟩
  by_cases htor : IsInCoordTorus x.blowdown
  · exact subset_closure ⟨hx_not, htor, hx_van⟩
  rw [isInCoordTorus_def] at htor; push Not at htor
  obtain ⟨k, hxk⟩ := htor
  obtain ⟨hka, hkb, hab, htri⟩ := fin3_succAbove_spec k
  set a : Fin 3 := k.succAbove 0
  set b : Fin 3 := k.succAbove 1
  have hne_pair : ∀ m n : Fin 3, m ≠ k → n ≠ k → m ≠ n → x.blowdown.rep m ≠ 0 := by
    intro m n hmk hnk hmn hm0
    apply hx_not; refine ⟨⟨n.1, by omega⟩, (hstd n).trans ?_⟩
    have hnp : x.blowdown.rep n ≠ 0 := fun hn0 ↦ x.blowdown.rep_ne_zero (funext fun i ↦ by
      rcases fin3_exhaust hmk hnk hmn i with rfl | rfl | rfl <;> assumption)
    symm; rw [← x.blowdown.mk_rep, stdThreePoints_def, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (x.blowdown.rep n) hnp, funext fun i ↦ ?_⟩
    rcases fin3_exhaust hmk hnk hmn i with rfl | rfl | rfl
    · simp [Pi.single_eq_of_ne hnk.symm, hxk]
    · simp [Pi.single_eq_of_ne hmn, hm0]
    · simp
  have hxa : x.blowdown.rep a ≠ 0 := hne_pair a b hka.symm hkb.symm hab
  have hxb : x.blowdown.rep b ≠ 0 := hne_pair b a hkb.symm hka.symm hab.symm
  let u : ℂ := x.blowdown.rep a / x.blowdown.rep b
  have hu0 : u ≠ 0 := div_ne_zero hxa hxb
  let v : ℂ → ℂ → ℂ³ := fun t z i ↦ if i = k then t else if i = a then z else 1
  have hv_ne : ∀ t z : ℂ, v t z ≠ 0 := fun t z h0 ↦ by
    have hb := congrFun h0 b; simp [v, hkb.symm, hab.symm] at hb
  have hv_0u : Projectivization.mk ℂ (v 0 u) (hv_ne 0 u) = x.blowdown := by
    rw [← x.blowdown.mk_rep, Projectivization.mk_eq_mk_iff]
    refine ⟨(Units.mk0 (x.blowdown.rep b) hxb)⁻¹, funext fun i ↦ ?_⟩
    rcases htri i with rfl | rfl | rfl
    · simp [v, hxk]
    · simp only [v, u, hka.symm, ↓reduceIte, Units.smul_def, Units.val_inv_eq_inv_val,
        Units.val_mk0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
    · simp only [v, hkb.symm, hab.symm, ↓reduceIte, Units.smul_def, Units.val_inv_eq_inv_val,
        Units.val_mk0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hxb]
  let H : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval (fun i : Fin 3 ↦
    if i = k then MvPolynomial.X 0 else if i = a then MvPolynomial.X 1 else 1) F
  have hH_eval : ∀ t z : ℂ, MvPolynomial.eval ![t, z] H = MvPolynomial.eval (v t z) F :=
      fun t z ↦ by
    have hcomp := MvPolynomial.comp_aeval_apply (fun i : Fin 3 ↦
      if i = k then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)
      else if i = a then MvPolynomial.X 1 else 1) (MvPolynomial.aeval ![t, z]) F
    have heq : (fun i : Fin 3 ↦ MvPolynomial.aeval ![t, z]
        (if i = k then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)
         else if i = a then MvPolynomial.X 1 else 1)) = v t z := by
      ext i; by_cases hik : i = k <;> by_cases hia : i = a <;> simp [v, hik, hia, hka.symm]
    rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval]
    exact hcomp.trans (by rw [heq])
  have hF_hom : F.IsHomogeneous ℓ.1.toNat := (mem_polyMultiplicitySpace_iff.mp hF).1
  have hH0u : MvPolynomial.eval ![0, u] H = 0 := by
    rw [hH_eval, ← projPolyVanishes_mk_iff_of_isHomogeneous hF_hom (v 0 u) (hv_ne 0 u), hv_0u]
    exact hx_van
  have hH_ne : MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℂ) H ≠ 0 :=
    aeval_zero_X_ne_zero_of_not_dvd_X hF_hom
      (not_dvd_X_of_isDelPezzoMinusOne_stdThreePoints hr3 hr8 hgp hstd hℓ hd1 hd1' hF hF0 k)
  rw [mem_closure_iff_nhds]
  intro U hU
  let φ : ℂ × ℂ → ℙ² := fun p ↦ Projectivization.mk ℂ (v p.1 p.2) (hv_ne p.1 p.2)
  have hφ_cont : Continuous φ :=
    Projectivization.isOpenQuotientMap_mk'.continuous.comp
      (Continuous.subtype_mk (continuous_pi fun i ↦ by
        by_cases hik : i = k
        · simp only [v, hik, ↓reduceIte]; exact continuous_fst
        · by_cases hia : i = a
          · simp only [v, hia, hka.symm, ↓reduceIte]; exact continuous_snd
          · simp only [v, hik, hia, ↓reduceIte]; exact continuous_const) _)
  have hU_nhds : {p : ℂ × ℂ | ∃ hnot : φ p ∉ Set.range pts,
      liftFromComplement pts ⟨φ p, hnot⟩ ∈ U} ∈ 𝓝 ((0, u) : ℂ × ℂ) := by
    let Vopen : Set (ℂ × ℂ) := φ ⁻¹' (Set.range pts)ᶜ
    have hV_open : IsOpen Vopen := (Set.finite_range pts).isClosed.isOpen_compl.preimage hφ_cont
    have h0V : ((0, u) : ℂ × ℂ) ∈ Vopen := by simpa [Vopen, φ, hv_0u] using hx_not
    have hcont_lift : Continuous (fun p : Vopen ↦ liftFromComplement pts ⟨φ p.1, p.2⟩) :=
      (contMDiff_liftFromComplement pts).continuous.comp
        (Continuous.subtype_mk (hφ_cont.comp continuous_subtype_val) _)
    have hpre_open :
        IsOpen ((fun p : Vopen ↦ liftFromComplement pts ⟨φ p.1, p.2⟩) ⁻¹' interior U) :=
      isOpen_interior.preimage hcont_lift
    have hpre_mem : (⟨(0, u), h0V⟩ : Vopen) ∈
        (fun p : Vopen ↦ liftFromComplement pts ⟨φ p.1, p.2⟩) ⁻¹' interior U := by
      change liftFromComplement pts ⟨φ (0, u), h0V⟩ ∈ interior U
      have hl : liftFromComplement pts ⟨φ (0, u), h0V⟩ = x := by
        rw [show (⟨φ (0, u), h0V⟩ : blowupComplementOpens pts) = ⟨x.blowdown, hx_not⟩ from
          Subtype.ext hv_0u]
        exact liftFromComplement_blowdown hx_not
      rw [hl]; exact mem_interior_iff_mem_nhds.mpr hU
    have himg_open : IsOpen (Subtype.val '' ((fun p : Vopen ↦
        liftFromComplement pts ⟨φ p.1, p.2⟩) ⁻¹' interior U)) :=
      hV_open.isOpenEmbedding_subtypeVal.isOpenMap _ hpre_open
    refine Filter.mem_of_superset (himg_open.mem_nhds ⟨⟨(0, u), h0V⟩, hpre_mem, rfl⟩) ?_
    rintro _ ⟨⟨p, hpV⟩, hpU, rfl⟩
    exact ⟨hpV, interior_subset hpU⟩
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  obtain ⟨t, z, ht0, ht_lt, hzu_lt, hHtz⟩ :=
    exists_root_near_of_aeval_zero_X_ne_zero hH0u hH_ne (lt_min hε_pos (norm_pos_iff.mpr hu0))
  have hdist : dist (t, z) ((0, u) : ℂ × ℂ) < ε := by
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm]
    exact ⟨ht_lt.trans_le (min_le_left _ _), hzu_lt.trans_le (min_le_left _ _)⟩
  obtain ⟨hnot_tz, hmem_U⟩ := hball hdist
  have hz0 : z ≠ 0 := fun hz ↦ by
    rw [hz, zero_sub, norm_neg] at hzu_lt; exact (min_le_right ε ‖u‖).not_gt hzu_lt
  refine ⟨liftFromComplement pts ⟨φ (t, z), hnot_tz⟩, hmem_U, ?_, ?_, ?_⟩
  · simpa using hnot_tz
  · rw [blowdown_liftFromComplement, isInCoordTorus_mk_iff]
    intro i; rcases htri i with rfl | rfl | rfl
    · simp [v, ht0]
    · simp [v, hka.symm, hz0]
    · simp [v, hkb.symm, hab.symm]
  · rw [blowdown_liftFromComplement, projPolyVanishes_mk_iff_of_isHomogeneous hF_hom, ← hH_eval]
    exact hHtz

end PerturbationAndDensity

/-! ### 3. Weyl-Group Equivariance of Geometric Lines -/

section WeylEquivariance

private lemma diffeomorph_image_closure {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ² M] [ChartedSpace ℂ² N] (e : M ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ N) (s : Set M) :
    e '' closure s = closure (e '' s) :=
  e.toHomeomorph.image_closure s

private lemma delPezzoCremonaEquiv_exceptional_of_ge {r : ℕ} (hr3 : 3 ≤ r) {i : Fin r}
    (hi : 3 ≤ i.1) :
    delPezzoCremonaEquiv r hr3 (delPezzoExceptional r i) = delPezzoExceptional r i := by
  have hf0 : delPezzoForm r (delPezzoExceptional r i)
      (cremonaRoot r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) = 0 := by
    rw [delPezzoForm_apply, delPezzoExceptional_fst, zero_mul, zero_sub,
      Finset.sum_eq_single i (fun b _ hb ↦ by simp [delPezzoExceptional_snd, hb])
        (fun h ↦ (h (Finset.mem_univ i)).elim)]
    have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hi1 : i ≠ ⟨1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hi2 : i ≠ ⟨2, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    simp [delPezzoExceptional_snd, cremonaRoot_snd, hi0, hi1, hi2]
  simp [delPezzoCremonaEquiv_apply, cremonaReflection_apply, hf0]

/-- Equivariance of `delPezzoLine` under `complexPlaneBlowupCongr`. -/
theorem image_delPezzoLine_complexPlaneBlowupCongr {r : ℕ} (hr8 : r ≤ 8)
    {pts₁ pts₂ : Fin r ↪ ℙ²} (hgp₁ : IsInDelPezzoGeneralPosition pts₁)
    (hgp₂ : IsInDelPezzoGeneralPosition pts₂) (h : ∀ i, pts₁ i = pts₂ i)
    (ℓ : ℤ × (Fin r → ℤ)) :
    complexPlaneBlowupCongr h '' delPezzoLine hr8 hgp₁ ℓ = delPezzoLine hr8 hgp₂ ℓ := by
  by_cases hE : ∃ i : Fin r, ℓ = delPezzoExceptional r i
  · obtain ⟨i, rfl⟩ := hE
    rw [delPezzoLine_exceptional, delPezzoLine_exceptional,
      image_exceptionalCurve_complexPlaneBlowupCongr]
  · by_cases hℓ : IsDelPezzoMinusOne r ℓ
    · have hd1 : 1 ≤ ℓ.1 := by
        have h0 := (degree_bounds_of_isDelPezzoMinusOne hr8 hℓ).1
        rcases eq_or_lt_of_le h0 with hz | hp
        · exact (hE (exists_eq_delPezzoExceptional_of_fst_eq_zero hℓ hz.symm)).elim
        · omega
      let F := delPezzoLinePoly hr8 hgp₁ hℓ hd1
      have hF₁ := delPezzoLinePoly_mem hr8 hgp₁ hℓ hd1
      have hF0 := delPezzoLinePoly_ne_zero hr8 hgp₁ hℓ hd1
      have hpts_eq : (pts₁ : Fin r → ℙ²) = pts₂ := funext h
      have hF₂ : F ∈ polyMultiplicitySpace pts₂ ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat) :=
        hpts_eq ▸ hF₁
      rw [delPezzoLine_eq_closure_of_mem hr8 hgp₁ hℓ hd1 hF₁ hF0,
        delPezzoLine_eq_closure_of_mem hr8 hgp₂ hℓ hd1 hF₂ hF0,
        diffeomorph_image_closure]
      congr 1; ext y; constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        exact ⟨by simpa [hpts_eq] using hx1, by simpa [blowdown_complexPlaneBlowupCongr] using hx2⟩
      · rintro ⟨hy1, hy2⟩
        exact ⟨(complexPlaneBlowupCongr h).symm y,
          ⟨by simpa [hpts_eq] using hy1,
            by simpa [blowdown_complexPlaneBlowupCongr_symm] using hy2⟩,
          (complexPlaneBlowupCongr h).apply_symm_apply y⟩
    · rw [delPezzoLine_of_not_isDelPezzoMinusOne hr8 hgp₁ hℓ,
        delPezzoLine_of_not_isDelPezzoMinusOne hr8 hgp₂ hℓ, Set.image_empty]

/-- Equivariance of `delPezzoLine` under projective linear biholomorphisms
`complexPlaneBlowupLinear`. -/
theorem image_delPezzoLine_complexPlaneBlowupLinear {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hgp' : IsInDelPezzoGeneralPosition
      (pts.trans ⟨Projectivization.map A.toLinearMap A.injective,
        Projectivization.map_injective A.toLinearMap A.injective⟩))
    (ℓ : ℤ × (Fin r → ℤ)) :
    complexPlaneBlowupLinear pts A '' delPezzoLine hr8 hgp ℓ = delPezzoLine hr8 hgp' ℓ := by
  let pts' := pts.trans ⟨Projectivization.map A.toLinearMap A.injective,
    Projectivization.map_injective A.toLinearMap A.injective⟩
  have hpts' : (pts' : Fin r → ℙ²) = Projectivization.map A.toLinearMap A.injective ∘ pts :=
    funext fun _ ↦ rfl
  by_cases hE : ∃ i : Fin r, ℓ = delPezzoExceptional r i
  · obtain ⟨i, rfl⟩ := hE
    rw [delPezzoLine_exceptional, delPezzoLine_exceptional,
      image_exceptionalCurve_complexPlaneBlowupLinear]
  · by_cases hℓ : IsDelPezzoMinusOne r ℓ
    · have hd1 : 1 ≤ ℓ.1 := by
        have h0 := (degree_bounds_of_isDelPezzoMinusOne hr8 hℓ).1
        rcases eq_or_lt_of_le h0 with hz | hp
        · exact (hE (exists_eq_delPezzoExceptional_of_fst_eq_zero hℓ hz.symm)).elim
        · omega
      let F := delPezzoLinePoly hr8 hgp hℓ hd1
      have hF := delPezzoLinePoly_mem hr8 hgp hℓ hd1
      have hF0 := delPezzoLinePoly_ne_zero hr8 hgp hℓ hd1
      let eP := polyMultiplicitySpaceLinearEquiv A pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat)
      let G : MvPolynomial (Fin 3) ℂ := (eP ⟨F, hF⟩).1
      have hG_eq : G = MvPolynomial.linearSubst (LinearMap.toMatrix' A.symm.toLinearMap) F :=
        coe_polyMultiplicitySpaceLinearEquiv_apply A pts _ _ ⟨F, hF⟩
      have hG : G ∈ polyMultiplicitySpace pts' ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat) :=
        hpts'.symm ▸ (eP ⟨F, hF⟩).2
      have hG0 : G ≠ 0 := fun h ↦ by
        have h0 : eP ⟨F, hF⟩ = eP 0 := by rw [map_zero]; exact Subtype.ext h
        exact hF0 (congrArg Subtype.val (eP.injective h0))
      rw [delPezzoLine_eq_closure_of_mem hr8 hgp hℓ hd1 hF hF0,
        delPezzoLine_eq_closure_of_mem hr8 hgp' hℓ hd1 hG hG0,
        diffeomorph_image_closure]
      congr 1; ext y
      have hmap_symm : ∀ p : ℙ², Projectivization.map A.symm.toLinearMap A.symm.injective
          (Projectivization.map A.toLinearMap A.injective p) = p := fun p ↦ by
        induction p using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
      have hmap_apply : ∀ p : ℙ², Projectivization.map A.toLinearMap A.injective
          (Projectivization.map A.symm.toLinearMap A.symm.injective p) = p := fun p ↦ by
        induction p using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        refine ⟨fun ⟨i, hi⟩ ↦ hx1 ⟨i, ?_⟩, ?_⟩
        · have hi' : Projectivization.map A.toLinearMap A.injective (pts i) =
              Projectivization.map A.toLinearMap A.injective x.blowdown := by
            simpa [blowdown_complexPlaneBlowupLinear] using hi
          exact Projectivization.map_injective A.toLinearMap A.injective hi'
        · rw [hG_eq, blowdown_complexPlaneBlowupLinear, projPolyVanishes_linearSubst_iff, hmap_symm]
          exact hx2
      · rintro ⟨hy1, hy2⟩
        refine ⟨(complexPlaneBlowupLinear pts A).symm y, ⟨?_, ?_⟩,
          (complexPlaneBlowupLinear pts A).apply_symm_apply y⟩
        · rintro ⟨i, hi⟩
          rw [blowdown_complexPlaneBlowupLinear_symm] at hi
          apply hy1; refine ⟨i, ?_⟩
          have := congrArg (Projectivization.map A.toLinearMap A.injective) hi
          rwa [hmap_apply] at this
        · rw [blowdown_complexPlaneBlowupLinear_symm]
          rw [hG_eq] at hy2
          exact (projPolyVanishes_linearSubst_iff A.symm F y.blowdown).mp hy2
    · rw [delPezzoLine_of_not_isDelPezzoMinusOne hr8 hgp hℓ,
        delPezzoLine_of_not_isDelPezzoMinusOne hr8 hgp' hℓ, Set.image_empty]

/-- Equivariance of `delPezzoLine` under base-point permutation biholomorphisms
`complexPlaneBlowupPerm`. -/
theorem image_delPezzoLine_complexPlaneBlowupPerm {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (σ : Equiv.Perm (Fin r))
    (hgp' : IsInDelPezzoGeneralPosition (σ.symm.toEmbedding.trans pts))
    (ℓ : ℤ × (Fin r → ℤ)) :
    complexPlaneBlowupPerm pts σ '' delPezzoLine hr8 hgp ℓ =
      delPezzoLine hr8 hgp' (delPezzoPermEquiv r σ ℓ) := by
  by_cases hE : ∃ i : Fin r, ℓ = delPezzoExceptional r i
  · obtain ⟨i, rfl⟩ := hE
    rw [delPezzoPermEquiv_exceptional, delPezzoLine_exceptional, delPezzoLine_exceptional,
      image_exceptionalCurve_complexPlaneBlowupPerm]
  · by_cases hℓ : IsDelPezzoMinusOne r ℓ
    · have hd1 : 1 ≤ ℓ.1 := by
        have h0 := (degree_bounds_of_isDelPezzoMinusOne hr8 hℓ).1
        rcases eq_or_lt_of_le h0 with hz | hp
        · exact (hE (exists_eq_delPezzoExceptional_of_fst_eq_zero hℓ hz.symm)).elim
        · omega
      have hℓ' : IsDelPezzoMinusOne r (delPezzoPermEquiv r σ ℓ) :=
        (isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff
          (delPezzoPermEquiv_mem_delPezzoWeylGroup r σ) ℓ).mpr hℓ
      let F := delPezzoLinePoly hr8 hgp hℓ hd1
      have hF := delPezzoLinePoly_mem hr8 hgp hℓ hd1
      have hF0 := delPezzoLinePoly_ne_zero hr8 hgp hℓ hd1
      have hF' : F ∈ polyMultiplicitySpace (σ.symm.toEmbedding.trans pts)
          (delPezzoPermEquiv r σ ℓ).1.toNat
          (fun i ↦ (-(delPezzoPermEquiv r σ ℓ).2 i).toNat) := by
        rw [mem_polyMultiplicitySpace_iff] at hF ⊢
        exact ⟨hF.1, fun i ↦ hF.2 (σ.symm i)⟩
      rw [delPezzoLine_eq_closure_of_mem hr8 hgp hℓ hd1 hF hF0,
        delPezzoLine_eq_closure_of_mem hr8 hgp' hℓ' hd1 hF' hF0,
        diffeomorph_image_closure]
      congr 1; ext y
      have hrange : Set.range (σ.symm.toEmbedding.trans pts) = Set.range pts := by
        ext q; constructor
        · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨σ i, by simp⟩
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        exact ⟨by rwa [blowdown_complexPlaneBlowupPerm, hrange],
          by simpa [blowdown_complexPlaneBlowupPerm] using hx2⟩
      · rintro ⟨hy1, hy2⟩
        refine ⟨(complexPlaneBlowupPerm pts σ).symm y, ⟨?_, ?_⟩,
          (complexPlaneBlowupPerm pts σ).apply_symm_apply y⟩
        · rwa [blowdown_complexPlaneBlowupPerm_symm, ← hrange]
        · rwa [blowdown_complexPlaneBlowupPerm_symm]
    · have hℓ' : ¬ IsDelPezzoMinusOne r (delPezzoPermEquiv r σ ℓ) := fun h ↦
        hℓ ((isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff
          (delPezzoPermEquiv_mem_delPezzoWeylGroup r σ) ℓ).mp h)
      rw [delPezzoLine_of_not_isDelPezzoMinusOne hr8 hgp hℓ,
        delPezzoLine_of_not_isDelPezzoMinusOne hr8 hgp' hℓ', Set.image_empty]

private lemma image_delPezzoLine_stdCremonaBlowupEquiv_exceptional_lt {r : ℕ} (hr3 : 3 ≤ r)
    (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    (hgp' : IsInDelPezzoGeneralPosition (stdCremonaPtsEmb hr3 hstd htor)) (k : Fin 3) :
    stdCremonaBlowupEquiv hr3 hstd htor ''
        delPezzoLine hr8 hgp (delPezzoExceptional r ⟨k.1, by omega⟩) =
      delPezzoLine hr8 hgp'
        (delPezzoCremonaEquiv r hr3 (delPezzoExceptional r ⟨k.1, by omega⟩)) := by
  let e := stdCremonaBlowupEquiv hr3 hstd htor
  let pts' := stdCremonaPtsEmb hr3 hstd htor
  let ℓ' := delPezzoCremonaEquiv r hr3 (delPezzoExceptional r ⟨k.1, by omega⟩)
  have hℓ' : IsDelPezzoMinusOne r ℓ' :=
    (isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff
      (delPezzoCremonaEquiv_mem_delPezzoWeylGroup r hr3) _).mpr (isDelPezzoMinusOne_exceptional r _)
  obtain ⟨hka, hkb, hab, _⟩ := fin3_succAbove_spec k
  set a : Fin 3 := k.succAbove 0
  set b : Fin 3 := k.succAbove 1
  have hℓ'_eq : ℓ' = delPezzoHyperplane r - delPezzoExceptional r ⟨a.1, by omega⟩ -
      delPezzoExceptional r ⟨b.1, by omega⟩ := by
    have hform : delPezzoForm r (delPezzoExceptional r ⟨k.1, by omega⟩)
        (cremonaRoot r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) = 1 := by
      rw [delPezzoForm_apply, delPezzoExceptional_fst, zero_mul, zero_sub,
        Finset.sum_eq_single ⟨k.1, by omega⟩
          (fun j _ hj ↦ by simp [delPezzoExceptional_snd, hj])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
      have hcr : (cremonaRoot r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩).2 ⟨k.1, by omega⟩ =
          -1 := by
        simp only [cremonaRoot_snd, Pi.sub_apply, Pi.neg_apply, Pi.single_apply, Fin.ext_iff]
        fin_cases k <;> simp
      simp [delPezzoExceptional_snd, hcr]
    ext
    · simp [ℓ', delPezzoCremonaEquiv_apply, cremonaReflection_apply, hform]
    · rename_i i
      simp only [ℓ', delPezzoCremonaEquiv_apply, cremonaReflection_apply, hform, Prod.snd_add,
        Prod.snd_sub, delPezzoHyperplane_snd, delPezzoExceptional_snd, cremonaRoot_snd,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, one_smul, Pi.single_apply,
        Fin.ext_iff]
      fin_cases k
      · rw [show a.1 = 1 from rfl, show b.1 = 2 from rfl]
        by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> by_cases h2 : i.1 = 2 <;>
          simp [h0, h1, h2]
      · rw [show a.1 = 0 from rfl, show b.1 = 2 from rfl]
        by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> by_cases h2 : i.1 = 2 <;>
          simp [h0, h1, h2]
      · rw [show a.1 = 0 from rfl, show b.1 = 1 from rfl]
        by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> by_cases h2 : i.1 = 2 <;>
          simp [h0, h1, h2]
  have hX_mem : MvPolynomial.X k ∈
      polyMultiplicitySpace pts' ℓ'.1.toNat (fun i ↦ (-ℓ'.2 i).toNat) := by
    rw [mem_polyMultiplicitySpace_iff]
    have hd1 : ℓ'.1.toNat = 1 := by rw [hℓ'_eq]; simp
    refine ⟨hd1.symm ▸ MvPolynomial.isHomogeneous_X ℂ k, fun i ↦ ?_⟩
    have hmi : (-ℓ'.2 i).toNat =
        if i = ⟨a.1, by omega⟩ ∨ i = ⟨b.1, by omega⟩ then 1 else 0 := by
      rw [hℓ'_eq]
      simp only [Prod.snd_sub, delPezzoHyperplane_snd, delPezzoExceptional_snd, Pi.sub_apply,
        Pi.zero_apply, Pi.single_apply]
      have hab' : (⟨a.1, by omega⟩ : Fin r) ≠ ⟨b.1, by omega⟩ :=
        fun h ↦ hab (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
      by_cases hi1 : i = ⟨a.1, by omega⟩ <;> by_cases hi2 : i = ⟨b.1, by omega⟩ <;>
        simp [hi1, hi2, hab', hab'.symm]
    rw [hmi]; split_ifs with hi
    · rw [hasProjMultiplicityAtLeast_one_iff]
      rcases hi with rfl | rfl
      · have hp : pts' ⟨a.1, by omega⟩ = stdThreePoints a := by
          simp [pts', stdCremonaPtsEmb_apply, a.isLt, hstd a]
        rw [hp, stdThreePoints_def,
          projPolyVanishes_mk_iff_of_isHomogeneous (MvPolynomial.isHomogeneous_X ℂ k),
          MvPolynomial.eval_X]
        exact Pi.single_eq_of_ne (M := fun _ : Fin 3 ↦ ℂ) hka (1 : ℂ)
      · have hp : pts' ⟨b.1, by omega⟩ = stdThreePoints b := by
          simp [pts', stdCremonaPtsEmb_apply, b.isLt, hstd b]
        rw [hp, stdThreePoints_def,
          projPolyVanishes_mk_iff_of_isHomogeneous (MvPolynomial.isHomogeneous_X ℂ k),
          MvPolynomial.eval_X]
        exact Pi.single_eq_of_ne (M := fun _ : Fin 3 ↦ ℂ) hkb (1 : ℂ)
    · exact hasProjMultiplicityAtLeast_zero_right _ _
  rw [delPezzoLine_exceptional,
    delPezzoLine_eq_closure_of_mem hr8 hgp' hℓ' (by rw [hℓ'_eq]; simp) hX_mem
      (MvPolynomial.X_ne_zero k)]
  have hS_eq : {y : ComplexPlaneBlowup pts' | y.blowdown ∉ Set.range pts' ∧
        projPolyVanishes (MvPolynomial.X k) y.blowdown} =
      (e '' exceptionalCurve pts ⟨k.1, by omega⟩) \
        (e '' {x : ComplexPlaneBlowup pts | x ∈ exceptionalCurve pts ⟨k.1, by omega⟩ ∧
          (e x).blowdown ∈ Set.range pts'}) := by
    ext y; constructor
    · rintro ⟨hy_not, hy_van⟩
      rw [projPolyVanishes_iff_eval_rep (MvPolynomial.isHomogeneous_X ℂ k),
        MvPolynomial.eval_X] at hy_van
      have hmem := (mem_image_exceptionalCurve_stdCremonaBlowupEquiv_of_not_mem_range hr3 hstd htor
        k hy_not).mpr hy_van
      exact ⟨hmem, fun ⟨x, hx, hxy⟩ ↦ hy_not (hxy ▸ hx.2)⟩
    · rintro ⟨⟨x, hxE, rfl⟩, hnot⟩
      have hy_not : (e x).blowdown ∉ Set.range pts' := fun hmem ↦
        hnot ⟨x, ⟨hxE, hmem⟩, rfl⟩
      refine ⟨hy_not, ?_⟩
      rw [projPolyVanishes_iff_eval_rep (MvPolynomial.isHomogeneous_X ℂ k), MvPolynomial.eval_X]
      exact (mem_image_exceptionalCurve_stdCremonaBlowupEquiv_of_not_mem_range hr3 hstd htor
        k hy_not).mp ⟨x, hxE, rfl⟩
  rw [hS_eq]
  have hcl : IsClosed (e '' exceptionalCurve pts ⟨k.1, by omega⟩) :=
    (e.toHomeomorph.isClosed_image).mpr (isClosed_exceptionalCurve pts _)
  refine le_antisymm ?_ (closure_minimal Set.sdiff_subset hcl)
  obtain ⟨g, hg⟩ := exists_centeredFrameAt (pts ⟨k.1, by omega⟩)
  let f : OnePoint ℂ → ComplexPlaneBlowup pts' := e ∘ exceptionalCurveMap pts ⟨k.1, by omega⟩ g hg
  have hf_emb : Topology.IsClosedEmbedding f :=
    e.toHomeomorph.isClosedEmbedding.comp (isClosedEmbedding_exceptionalCurveMap pts _ g hg)
  have hf_range : Set.range f = e '' exceptionalCurve pts ⟨k.1, by omega⟩ := by
    rw [Set.range_comp, range_exceptionalCurveMap]
  rw [← hf_range]
  exact dense_sdiff_finite_of_closedEmbedding_onePoint hf_emb
    ((finite_exceptionalCurve_blowdown_mem_range_cremona hr3 hstd htor k).image e)

private lemma image_delPezzoLine_stdCremonaBlowupEquiv_pos {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    (hgp' : IsInDelPezzoGeneralPosition (stdCremonaPtsEmb hr3 hstd htor))
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1)
    (hd1' : 1 ≤ (delPezzoCremonaEquiv r hr3 ℓ).1) :
    stdCremonaBlowupEquiv hr3 hstd htor '' delPezzoLine hr8 hgp ℓ =
      delPezzoLine hr8 hgp' (delPezzoCremonaEquiv r hr3 ℓ) := by
  let e := stdCremonaBlowupEquiv hr3 hstd htor
  let pts' := stdCremonaPtsEmb hr3 hstd htor
  have hpts'_eq : (pts' : Fin r → ℙ²) = stdCremonaPoints pts :=
    funext (stdCremonaPtsEmb_apply hr3 hstd htor)
  let ℓ' := delPezzoCremonaEquiv r hr3 ℓ
  have hℓ' : IsDelPezzoMinusOne r ℓ' :=
    (isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff
      (delPezzoCremonaEquiv_mem_delPezzoWeylGroup r hr3) ℓ).mpr hℓ
  have hinv_ℓ : delPezzoCremonaEquiv r hr3 ℓ' = ℓ :=
    cremonaReflection_involutive (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) ℓ
  have hstd' : ∀ k : Fin 3, pts' ⟨k.1, by omega⟩ = stdThreePoints k := fun k ↦ by
    simp [pts', stdCremonaPtsEmb_apply, k.isLt, hstd k]
  let F := delPezzoLinePoly hr8 hgp hℓ hd1
  have hF := delPezzoLinePoly_mem hr8 hgp hℓ hd1
  have hF0 := delPezzoLinePoly_ne_zero hr8 hgp hℓ hd1
  have hrefl : delPezzoCremonaEquiv r hr3
      ((ℓ.1.toNat : ℤ), fun i ↦ -(((-ℓ.2 i).toNat : ℕ) : ℤ)) =
      ((ℓ'.1.toNat : ℤ), fun i ↦ -(((-ℓ'.2 i).toNat : ℕ) : ℤ)) := by
    have hl : ((ℓ.1.toNat : ℤ), fun i ↦ -(((-ℓ.2 i).toNat : ℕ) : ℤ)) = ℓ := by
      ext; · exact Int.toNat_of_nonneg (by omega)
      · rename_i i
        have := nonpos_snd_of_isDelPezzoMinusOne_pos hr8 hℓ hd1 i
        change -(((-ℓ.2 i).toNat : ℕ) : ℤ) = ℓ.2 i; omega
    have hr_eq : ((ℓ'.1.toNat : ℤ), fun i ↦ -(((-ℓ'.2 i).toNat : ℕ) : ℤ)) = ℓ' := by
      have hℓ'1 : 1 ≤ ℓ'.1 := hd1'
      ext; · exact Int.toNat_of_nonneg (by omega)
      · rename_i i
        have := nonpos_snd_of_isDelPezzoMinusOne_pos hr8 hℓ' hd1' i
        change -(((-ℓ'.2 i).toNat : ℕ) : ℤ) = ℓ'.2 i; omega
    rw [hl, hr_eq]
  let eP := stdCremonaPolyEquiv hr3 hstd htor hrefl
  let G : MvPolynomial (Fin 3) ℂ := (eP ⟨F, hF⟩).1
  have hG_eq : G = cremonaStrictTransform ℓ.1.toNat (fun k ↦ (-ℓ.2 ⟨k.1, by omega⟩).toNat) F :=
    coe_stdCremonaPolyEquiv_apply hr3 hstd htor hrefl ⟨F, hF⟩
  have hG : G ∈ polyMultiplicitySpace pts' ℓ'.1.toNat (fun i ↦ (-ℓ'.2 i).toNat) :=
    hpts'_eq.symm ▸ (eP ⟨F, hF⟩).2
  have hG0 : G ≠ 0 := fun h ↦ by
    have h0 : eP ⟨F, hF⟩ = eP 0 := by rw [map_zero]; exact Subtype.ext h
    exact hF0 (congrArg Subtype.val (eP.injective h0))
  rw [← closure_inter_coordTorus_eq hr3 hr8 hgp hstd hℓ hd1 hd1' hF hF0,
    ← closure_inter_coordTorus_eq hr3 hr8 hgp' hstd' hℓ' hd1' (hinv_ℓ.symm ▸ hd1) hG hG0,
    diffeomorph_image_closure]
  congr 1; ext y
  have hvan_equiv : ∀ p : ℙ², IsInCoordTorus p →
      (projPolyVanishes G (cremonaPoint p) ↔ projPolyVanishes F p) := fun p hp ↦ by
    have hp' : ∀ k : Fin 3, p.rep k ≠ 0 := by rwa [isInCoordTorus_def] at hp
    have hF_hom : F.IsHomogeneous ℓ.1.toNat := (mem_polyMultiplicitySpace_iff.mp hF).1
    have hG_hom : G.IsHomogeneous ℓ'.1.toNat := (mem_polyMultiplicitySpace_iff.mp hG).1
    let v := p.rep
    let w : ℂ³ := ![v 1 * v 2, v 0 * v 2, v 0 * v 1]
    have hw_ne : w ≠ 0 := fun h0 ↦
      mul_ne_zero (hp' 1) (hp' 2) (by simpa [w] using congrFun h0 0)
    have hcr_eq : cremonaPoint p = Projectivization.mk ℂ w hw_ne := by
      conv_lhs => rw [← p.mk_rep]
      exact cremonaPoint_mk_of_ne_zero p.rep_ne_zero hw_ne
    rw [hcr_eq, projPolyVanishes_mk_iff_of_isHomogeneous hG_hom,
      projPolyVanishes_iff_eval_rep hF_hom]
    have hfac := monomial_mul_cremonaStrictTransform hF_hom
      (fun k ↦ hstd k ▸ (mem_polyMultiplicitySpace_iff.mp hF).2 ⟨k.1, by omega⟩)
    have hev := congrArg (MvPolynomial.eval w) hfac
    rw [map_mul, eval_cremonaPullback, ← hG_eq] at hev
    have hmon_ne : MvPolynomial.eval w
        (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun k : Fin 3 ↦ (-ℓ.2 ⟨k.1, by omega⟩).toNat) 1) ≠
        0 := by
      rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (by simp),
        Fin.prod_univ_three]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (hp' 1) (hp' 2)))
        (pow_ne_zero _ (mul_ne_zero (hp' 0) (hp' 2))))
        (pow_ne_zero _ (mul_ne_zero (hp' 0) (hp' 1)))
    have hvec : (![w 1 * w 2, w 0 * w 2, w 0 * w 1] : ℂ³) = (v 0 * v 1 * v 2) • v := by
      ext k; fin_cases k <;> simp [w] <;> ring
    rw [hvec, hF_hom.eval_smul] at hev
    have hc_ne : (v 0 * v 1 * v 2) ^ ℓ.1.toNat ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (mul_ne_zero (hp' 0) (hp' 1)) (hp' 2))
    have hmul_iff : MvPolynomial.eval w
        (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun k : Fin 3 ↦ (-ℓ.2 ⟨k.1, by omega⟩).toNat) 1) *
        MvPolynomial.eval w G = 0 ↔ MvPolynomial.eval w G = 0 := by
      rw [mul_eq_zero, or_iff_right hmon_ne]
    rw [← hmul_iff, hev, mul_eq_zero, or_iff_right hc_ne]
  constructor
  · rintro ⟨x, ⟨hx_not, hx_tor, hx_van⟩, rfl⟩
    have hbd : (e x).blowdown = cremonaPoint x.blowdown :=
      blowdown_stdCremonaBlowupEquiv_of_isInCoordTorus hr3 hstd htor hx_tor
    refine ⟨?_, hbd ▸ hx_tor.cremonaPoint,
      hbd ▸ (hvan_equiv x.blowdown hx_tor).mpr hx_van⟩
    rintro ⟨j, hj⟩
    rw [hbd] at hj
    by_cases hj3 : j.1 < 3
    · rw [stdCremonaPtsEmb_apply, stdCremonaPoints_of_lt _ hj3,
        show j = ⟨(⟨j.1, hj3⟩ : Fin 3).1, by omega⟩ from rfl, hstd ⟨j.1, hj3⟩] at hj
      exact cremonaPoint_ne_stdThreePoints hx_tor ⟨j.1, hj3⟩ hj.symm
    · have hge3 : 3 ≤ j.1 := not_lt.mp hj3
      rw [stdCremonaPtsEmb_apply, stdCremonaPoints_of_ge _ hge3] at hj
      apply hx_not; refine ⟨j, ?_⟩
      have := congrArg cremonaPoint hj
      rwa [cremonaPoint_cremonaPoint_of_isInCoordTorus (htor j hge3),
        cremonaPoint_cremonaPoint_of_isInCoordTorus hx_tor] at this
  · rintro ⟨hy_not, hy_tor, hy_van⟩
    have hbd : (e.symm y).blowdown = cremonaPoint y.blowdown :=
      blowdown_stdCremonaBlowupEquiv_symm_of_isInCoordTorus hr3 hstd htor hy_tor
    refine ⟨e.symm y, ⟨?_, hbd ▸ hy_tor.cremonaPoint, ?_⟩, e.apply_symm_apply y⟩
    · rintro ⟨j, hj⟩
      rw [hbd] at hj
      by_cases hj3 : j.1 < 3
      · rw [show j = ⟨(⟨j.1, hj3⟩ : Fin 3).1, by omega⟩ from rfl, hstd ⟨j.1, hj3⟩] at hj
        exact cremonaPoint_ne_stdThreePoints hy_tor ⟨j.1, hj3⟩ hj.symm
      · have hge3 : 3 ≤ j.1 := not_lt.mp hj3
        apply hy_not; refine ⟨j, ?_⟩
        rw [stdCremonaPtsEmb_apply, stdCremonaPoints_of_ge _ hge3]
        have := congrArg cremonaPoint hj
        rwa [cremonaPoint_cremonaPoint_of_isInCoordTorus hy_tor] at this
    · rw [hbd]
      refine (hvan_equiv (cremonaPoint y.blowdown) hy_tor.cremonaPoint).mp ?_
      rwa [cremonaPoint_cremonaPoint_of_isInCoordTorus hy_tor]

private lemma image_delPezzoLine_stdCremonaBlowupEquiv {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    (hgp' : IsInDelPezzoGeneralPosition (stdCremonaPtsEmb hr3 hstd htor))
    (ℓ : ℤ × (Fin r → ℤ)) :
    stdCremonaBlowupEquiv hr3 hstd htor '' delPezzoLine hr8 hgp ℓ =
      delPezzoLine hr8 hgp' (delPezzoCremonaEquiv r hr3 ℓ) := by
  let e := stdCremonaBlowupEquiv hr3 hstd htor
  let pts' := stdCremonaPtsEmb hr3 hstd htor
  have hpts'_eq : (pts' : Fin r → ℙ²) = stdCremonaPoints pts :=
    funext (stdCremonaPtsEmb_apply hr3 hstd htor)
  let ℓ' := delPezzoCremonaEquiv r hr3 ℓ
  by_cases hℓ : IsDelPezzoMinusOne r ℓ
  · have hℓ' : IsDelPezzoMinusOne r ℓ' :=
      (isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff
        (delPezzoCremonaEquiv_mem_delPezzoWeylGroup r hr3) ℓ).mpr hℓ
    by_cases hE : ∃ i : Fin r, ℓ = delPezzoExceptional r i
    · obtain ⟨i, rfl⟩ := hE
      by_cases hi3 : i.1 < 3
      · exact image_delPezzoLine_stdCremonaBlowupEquiv_exceptional_lt hr3 hr8 hgp hstd htor hgp'
          ⟨i.1, hi3⟩
      · have hge3 : 3 ≤ i.1 := not_lt.mp hi3
        rw [delPezzoCremonaEquiv_exceptional_of_ge hr3 hge3,
          delPezzoLine_exceptional, delPezzoLine_exceptional]
        exact image_exceptionalCurve_stdCremonaBlowupEquiv_ge hr3 hstd htor hge3
    · have hd1 : 1 ≤ ℓ.1 := by
        have h0 := (degree_bounds_of_isDelPezzoMinusOne hr8 hℓ).1
        rcases eq_or_lt_of_le h0 with hz | hp
        · exact (hE (exists_eq_delPezzoExceptional_of_fst_eq_zero hℓ hz.symm)).elim
        · omega
      by_cases hE' : ∃ i : Fin r, ℓ' = delPezzoExceptional r i
      · obtain ⟨i, hi'⟩ := hE'
        have hinv_ℓ : delPezzoCremonaEquiv r hr3 ℓ' = ℓ :=
          cremonaReflection_involutive (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) ℓ
        have hi3 : i.1 < 3 := by
          by_contra! hge3
          rw [hi', delPezzoCremonaEquiv_exceptional_of_ge hr3 hge3] at hinv_ℓ
          exact hE ⟨i, hinv_ℓ.symm⟩
        have hstd' : ∀ k : Fin 3, pts' ⟨k.1, by omega⟩ = stdThreePoints k := fun k ↦ by
          simp [pts', stdCremonaPtsEmb_apply, k.isLt, hstd k]
        have htor' : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts' j) := fun j hj ↦ by
          simp only [pts', stdCremonaPtsEmb_apply, stdCremonaPoints_of_ge _ hj]
          exact (htor j hj).cremonaPoint
        have hcongr_pts : ∀ j : Fin r, (stdCremonaPtsEmb hr3 hstd' htor') j = pts j := fun j ↦ by
          rw [stdCremonaPtsEmb_apply, hpts'_eq]
          exact congrFun (stdCremonaPoints_stdCremonaPoints htor) j
        have hgp'' : IsInDelPezzoGeneralPosition (stdCremonaPtsEmb hr3 hstd' htor') := by
          rw [show (stdCremonaPtsEmb hr3 hstd' htor' : Fin r → ℙ²) = pts from funext hcongr_pts]
          exact hgp
        have hback := image_delPezzoLine_stdCremonaBlowupEquiv_exceptional_lt hr3 hr8 hgp' hstd'
          htor' hgp'' ⟨i.1, hi3⟩
        have hsymm_eq : (e.symm : ComplexPlaneBlowup pts' → ComplexPlaneBlowup pts) =
            complexPlaneBlowupCongr hcongr_pts ∘ stdCremonaBlowupEquiv hr3 hstd' htor' := by
          ext y : 1
          change e.symm y = complexPlaneBlowupCongr hcongr_pts
            (stdCremonaBlowupEquiv hr3 hstd' htor' y)
          have hsub : closure (liftFromComplement pts' ''
              {q : blowupComplementOpens pts' | IsInCoordTorus q.1}) ⊆
              {z : ComplexPlaneBlowup pts' | e.symm z = complexPlaneBlowupCongr hcongr_pts
                (stdCremonaBlowupEquiv hr3 hstd' htor' z)} := by
            refine closure_minimal ?_ (isClosed_eq e.symm.continuous
              ((complexPlaneBlowupCongr hcongr_pts).continuous.comp
                (stdCremonaBlowupEquiv hr3 hstd' htor').continuous))
            rintro _ ⟨q, hq, rfl⟩
            have hq_tor : IsInCoordTorus q.1 := hq
            have htor_q : IsInCoordTorus (liftFromComplement pts' q).blowdown := by
              rwa [blowdown_liftFromComplement]
            have hbd_eq : (e.symm (liftFromComplement pts' q)).blowdown =
                (complexPlaneBlowupCongr hcongr_pts
                  (stdCremonaBlowupEquiv hr3 hstd' htor'
                    (liftFromComplement pts' q))).blowdown := by
              rw [blowdown_stdCremonaBlowupEquiv_symm_of_isInCoordTorus hr3 hstd htor htor_q,
                blowdown_complexPlaneBlowupCongr,
                blowdown_stdCremonaBlowupEquiv_of_isInCoordTorus hr3 hstd' htor' htor_q]
            have hnot : (e.symm (liftFromComplement pts' q)).blowdown ∉ Set.range pts := by
              rw [blowdown_stdCremonaBlowupEquiv_symm_of_isInCoordTorus hr3 hstd htor htor_q,
                blowdown_liftFromComplement]
              rintro ⟨j, hj⟩
              by_cases hj3 : j.1 < 3
              · rw [show j = ⟨(⟨j.1, hj3⟩ : Fin 3).1, by omega⟩ from rfl,
                  hstd ⟨j.1, hj3⟩] at hj
                exact cremonaPoint_ne_stdThreePoints hq_tor ⟨j.1, hj3⟩ hj.symm
              · have hge3 : 3 ≤ j.1 := not_lt.mp hj3
                apply q.2; refine ⟨j, ?_⟩
                rw [stdCremonaPtsEmb_apply, stdCremonaPoints_of_ge _ hge3]
                have := congrArg cremonaPoint hj
                rwa [cremonaPoint_cremonaPoint_of_isInCoordTorus hq_tor] at this
            have hnot' : (complexPlaneBlowupCongr hcongr_pts
                (stdCremonaBlowupEquiv hr3 hstd' htor' (liftFromComplement pts' q))).blowdown ∉
                Set.range pts := by rwa [← hbd_eq]
            change e.symm (liftFromComplement pts' q) = complexPlaneBlowupCongr hcongr_pts
              (stdCremonaBlowupEquiv hr3 hstd' htor' (liftFromComplement pts' q))
            rw [← liftFromComplement_blowdown hnot, ← liftFromComplement_blowdown hnot']
            exact congrArg (liftFromComplement pts) (Subtype.ext hbd_eq)
          rw [(dense_liftFromComplement_coordTorus pts').closure_eq] at hsub
          exact hsub (Set.mem_univ y)
        have hstep : e.symm '' delPezzoLine hr8 hgp' ℓ' = delPezzoLine hr8 hgp ℓ := by
          rw [hi', hsymm_eq, Set.image_comp, hback,
            image_delPezzoLine_complexPlaneBlowupCongr hr8 hgp'' hgp hcongr_pts,
            show (⟨i.1, by omega⟩ : Fin r) = i from rfl, ← hi', hinv_ℓ]
        rw [← hstep, Set.image_image]
        change (fun x ↦ e (e.symm x)) '' delPezzoLine hr8 hgp' ℓ' = delPezzoLine hr8 hgp' ℓ'
        simp only [Diffeomorph.apply_symm_apply, Set.image_id']
      · have hd1' : 1 ≤ ℓ'.1 := by
          have h0 := (degree_bounds_of_isDelPezzoMinusOne hr8 hℓ').1
          rcases eq_or_lt_of_le h0 with hz | hp
          · exact (hE' (exists_eq_delPezzoExceptional_of_fst_eq_zero hℓ' hz.symm)).elim
          · exact Int.add_one_le_iff.mpr hp
        exact image_delPezzoLine_stdCremonaBlowupEquiv_pos hr3 hr8 hgp hstd htor hgp' hℓ hd1 hd1'
  · have hℓ' : ¬ IsDelPezzoMinusOne r ℓ' := fun h ↦
      hℓ ((isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff
        (delPezzoCremonaEquiv_mem_delPezzoWeylGroup r hr3) ℓ).mp h)
    rw [delPezzoLine_of_not_isDelPezzoMinusOne hr8 hgp hℓ,
      delPezzoLine_of_not_isDelPezzoMinusOne hr8 hgp' hℓ', Set.image_empty]

private lemma cremonaBlowupEquiv_eq_comp {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) = pts ⟨k.1, by omega⟩)
    (hstd_q : ∀ k : Fin 3,
      (pts.trans ⟨Projectivization.map A.symm.toLinearMap A.symm.injective,
        Projectivization.map_injective A.symm.toLinearMap A.symm.injective⟩) ⟨k.1, by omega⟩ =
        stdThreePoints k)
    (htor_q : ∀ j : Fin r, 3 ≤ j.1 →
      IsInCoordTorus
        ((pts.trans ⟨Projectivization.map A.symm.toLinearMap A.symm.injective,
          Projectivization.map_injective A.symm.toLinearMap A.symm.injective⟩) j))
    (hcongr : ∀ i : Fin r,
      ((stdCremonaPtsEmb hr3 hstd_q htor_q).trans
        ⟨Projectivization.map A.toLinearMap A.injective,
          Projectivization.map_injective A.toLinearMap A.injective⟩) i =
        cremonaPtsEmb hr3 hgp A hA i) :
    (cremonaBlowupEquiv hr3 hgp A hA :
        ComplexPlaneBlowup pts → ComplexPlaneBlowup (cremonaPtsEmb hr3 hgp A hA)) =
      ((((complexPlaneBlowupLinear pts A.symm).trans
          (stdCremonaBlowupEquiv hr3 hstd_q htor_q)).trans
        (complexPlaneBlowupLinear (stdCremonaPtsEmb hr3 hstd_q htor_q) A)).trans
        (complexPlaneBlowupCongr hcongr)) := by
  let qEmb := pts.trans ⟨Projectivization.map A.symm.toLinearMap A.symm.injective,
    Projectivization.map_injective A.symm.toLinearMap A.symm.injective⟩
  let e1 := complexPlaneBlowupLinear pts A.symm
  let lhs := cremonaBlowupEquiv hr3 hgp A hA
  let rhs := ((e1.trans (stdCremonaBlowupEquiv hr3 hstd_q htor_q)).trans
    (complexPlaneBlowupLinear (stdCremonaPtsEmb hr3 hstd_q htor_q) A)).trans
    (complexPlaneBlowupCongr hcongr)
  have hmap_symm : ∀ p : ℙ², Projectivization.map A.symm.toLinearMap A.symm.injective
      (Projectivization.map A.toLinearMap A.injective p) = p := fun p ↦ by
    induction p using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
  have hsub : closure (liftFromComplement qEmb ''
      {q : blowupComplementOpens qEmb | IsInCoordTorus q.1}) ⊆
      {z : ComplexPlaneBlowup qEmb | lhs (e1.symm z) = rhs (e1.symm z)} := by
    refine closure_minimal ?_ (isClosed_eq (lhs.continuous.comp e1.symm.continuous)
      (rhs.continuous.comp e1.symm.continuous))
    rintro _ ⟨q, hq, rfl⟩
    have hq_tor : IsInCoordTorus q.1 := hq
    have hbd_e1s : (e1.symm (liftFromComplement qEmb q)).blowdown =
        Projectivization.map A.toLinearMap A.injective q.1 := by
      have h1 := blowdown_complexPlaneBlowupLinear_symm A.symm (liftFromComplement qEmb q)
      rw [LinearEquiv.symm_symm, blowdown_liftFromComplement] at h1
      exact h1
    have hinv_bd : Projectivization.map A.symm.toLinearMap A.symm.injective
        (e1.symm (liftFromComplement qEmb q)).blowdown = q.1 := by
      rw [hbd_e1s, hmap_symm]
    have hbd_lhs : (lhs (e1.symm (liftFromComplement qEmb q))).blowdown =
        Projectivization.map A.toLinearMap A.injective (cremonaPoint q.1) := by
      rw [blowdown_cremonaBlowupEquiv_of_isInCoordTorus hr3 hgp A hA (hinv_bd.symm ▸ hq_tor),
        hinv_bd]
    have hbd_rhs : (rhs (e1.symm (liftFromComplement qEmb q))).blowdown =
        Projectivization.map A.toLinearMap A.injective (cremonaPoint q.1) := by
      change (complexPlaneBlowupCongr hcongr (complexPlaneBlowupLinear _ A
        (stdCremonaBlowupEquiv hr3 hstd_q htor_q
          (e1 (e1.symm (liftFromComplement qEmb q)))))).blowdown = _
      have htor_lift : IsInCoordTorus (liftFromComplement qEmb q).blowdown := by
        rwa [blowdown_liftFromComplement]
      rw [e1.apply_symm_apply, blowdown_complexPlaneBlowupCongr, blowdown_complexPlaneBlowupLinear,
        blowdown_stdCremonaBlowupEquiv_of_isInCoordTorus hr3 hstd_q htor_q htor_lift,
        blowdown_liftFromComplement]
    have hnot : Projectivization.map A.toLinearMap A.injective (cremonaPoint q.1) ∉
        Set.range (cremonaPtsEmb hr3 hgp A hA) := by
      rintro ⟨j, hj⟩
      rw [← hcongr j] at hj
      have hj' : stdCremonaPtsEmb hr3 hstd_q htor_q j = cremonaPoint q.1 :=
        Projectivization.map_injective A.toLinearMap A.injective hj
      rw [stdCremonaPtsEmb_apply] at hj'
      by_cases hj3 : j.1 < 3
      · rw [stdCremonaPoints_of_lt _ hj3,
          show j = ⟨(⟨j.1, hj3⟩ : Fin 3).1, by omega⟩ from rfl, hstd_q ⟨j.1, hj3⟩] at hj'
        exact cremonaPoint_ne_stdThreePoints hq_tor ⟨j.1, hj3⟩ hj'.symm
      · have hge3 : 3 ≤ j.1 := not_lt.mp hj3
        rw [stdCremonaPoints_of_ge _ hge3] at hj'
        apply q.2; refine ⟨j, ?_⟩
        have := congrArg cremonaPoint hj'
        rwa [cremonaPoint_cremonaPoint_of_isInCoordTorus (htor_q j hge3),
          cremonaPoint_cremonaPoint_of_isInCoordTorus hq_tor] at this
    have hnot_lhs : (lhs (e1.symm (liftFromComplement qEmb q))).blowdown ∉
        Set.range (cremonaPtsEmb hr3 hgp A hA) := hbd_lhs.symm ▸ hnot
    have hnot_rhs : (rhs (e1.symm (liftFromComplement qEmb q))).blowdown ∉
        Set.range (cremonaPtsEmb hr3 hgp A hA) := hbd_rhs.symm ▸ hnot
    change lhs (e1.symm (liftFromComplement qEmb q)) = rhs (e1.symm (liftFromComplement qEmb q))
    rw [← liftFromComplement_blowdown hnot_lhs, ← liftFromComplement_blowdown hnot_rhs]
    exact congrArg (liftFromComplement _) (Subtype.ext (hbd_lhs.trans hbd_rhs.symm))
  rw [(dense_liftFromComplement_coordTorus qEmb).closure_eq] at hsub
  funext x
  have hx : lhs (e1.symm (e1 x)) = rhs (e1.symm (e1 x)) := hsub (Set.mem_univ (e1 x))
  rw [e1.symm_apply_apply] at hx
  exact hx

/-- Equivariance of `delPezzoLine` under framed quadratic Cremona biholomorphisms
`cremonaBlowupEquiv`. -/
theorem image_delPezzoLine_cremonaBlowupEquiv {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) = pts ⟨k.1, by omega⟩)
    (hgp' : IsInDelPezzoGeneralPosition (cremonaPtsEmb hr3 hgp A hA))
    (ℓ : ℤ × (Fin r → ℤ)) :
    cremonaBlowupEquiv hr3 hgp A hA '' delPezzoLine hr8 hgp ℓ =
      delPezzoLine hr8 hgp' (delPezzoCremonaEquiv r hr3 ℓ) := by
  let qEmb := pts.trans ⟨Projectivization.map A.symm.toLinearMap A.symm.injective,
    Projectivization.map_injective A.symm.toLinearMap A.symm.injective⟩
  have hgp_q : IsInDelPezzoGeneralPosition qEmb := by
    rw [show (qEmb : Fin r → ℙ²) = Projectivization.map A.symm.toLinearMap A.symm.injective ∘ pts
      from funext fun _ ↦ rfl]
    exact hgp.map_linearEquiv A.symm
  have hstd_q : ∀ k : Fin 3, qEmb ⟨k.1, by omega⟩ = stdThreePoints k := fun k ↦ by
    simp only [qEmb, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, ← hA k]
    induction stdThreePoints k using Projectivization.ind with
    | h v hv => simp [Projectivization.map_mk]
  have htor_q : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (qEmb j) := fun _ hj ↦
    isInCoordTorus_of_isInDelPezzoGeneralPosition_stdThreePoints hr3 hgp_q hstd_q hj
  have hgp_std : IsInDelPezzoGeneralPosition (stdCremonaPtsEmb hr3 hstd_q htor_q) := by
    rw [show (stdCremonaPtsEmb hr3 hstd_q htor_q : Fin r → ℙ²) = stdCremonaPoints qEmb from
      funext (stdCremonaPtsEmb_apply hr3 hstd_q htor_q)]
    exact isInDelPezzoGeneralPosition_stdCremonaPoints hr3 hr8 hgp_q hstd_q
  have hgp_lin : IsInDelPezzoGeneralPosition
      ((stdCremonaPtsEmb hr3 hstd_q htor_q).trans ⟨Projectivization.map A.toLinearMap A.injective,
        Projectivization.map_injective A.toLinearMap A.injective⟩) := by
    rw [show ((stdCremonaPtsEmb hr3 hstd_q htor_q).trans
        ⟨Projectivization.map A.toLinearMap A.injective,
          Projectivization.map_injective A.toLinearMap A.injective⟩ : Fin r → ℙ²) =
        Projectivization.map A.toLinearMap A.injective ∘ stdCremonaPtsEmb hr3 hstd_q htor_q from
      funext fun _ ↦ rfl]
    exact hgp_std.map_linearEquiv A
  have hcongr : ∀ i : Fin r,
      ((stdCremonaPtsEmb hr3 hstd_q htor_q).trans
        ⟨Projectivization.map A.toLinearMap A.injective,
          Projectivization.map_injective A.toLinearMap A.injective⟩) i =
        cremonaPtsEmb hr3 hgp A hA i := fun i ↦ by
    rw [cremonaPtsEmb_apply, cremonaConfig_eq_map_stdCremonaPoints A pts]
    simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
      stdCremonaPtsEmb_apply, Function.comp_apply]
    exact congrArg (fun fn ↦ Projectivization.map A.toLinearMap A.injective
      (stdCremonaPoints fn i)) (funext fun _ ↦ rfl)
  rw [cremonaBlowupEquiv_eq_comp hr3 hgp A hA hstd_q htor_q hcongr]
  simp only [Diffeomorph.coe_trans, Set.image_comp]
  rw [image_delPezzoLine_complexPlaneBlowupLinear hr8 hgp A.symm hgp_q ℓ,
    image_delPezzoLine_stdCremonaBlowupEquiv hr3 hr8 hgp_q hstd_q htor_q hgp_std ℓ,
    image_delPezzoLine_complexPlaneBlowupLinear hr8 hgp_std A hgp_lin,
    image_delPezzoLine_complexPlaneBlowupCongr hr8 hgp_lin hgp']

/-- Equivariance of `delPezzoLine` under arbitrary Weyl-group biholomorphisms
`weylWordBlowupEquiv`. -/
theorem image_delPezzoLine_weylWordBlowupEquiv {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (w : DelPezzoWeylWord r) (ℓ : ℤ × (Fin r → ℤ)) :
    weylWordBlowupEquiv hr8 hgp w '' delPezzoLine hr8 hgp ℓ =
      delPezzoLine hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w) (w.eval.1 ℓ) := by
  induction w with
  | nil =>
    rw [weylWordBlowupEquiv_nil_eq, DelPezzoWeylWord.eval_nil]
    exact image_delPezzoLine_complexPlaneBlowupCongr hr8 hgp _ _ ℓ
  | perm σ w ih =>
    have hgp_p :
        IsInDelPezzoGeneralPosition (σ.symm.toEmbedding.trans (weylWordPts hr8 hgp w)) := by
      rw [show (σ.symm.toEmbedding.trans (weylWordPts hr8 hgp w) : Fin r → ℙ²) =
          weylWordPts hr8 hgp w ∘ σ.symm from funext fun _ ↦ rfl]
      exact (isInDelPezzoGeneralPosition_comp_perm_iff σ.symm).mpr
        (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w)
    rw [weylWordBlowupEquiv_perm_eq]
    simp only [Diffeomorph.coe_trans, Set.image_comp, ih]
    rw [image_delPezzoLine_complexPlaneBlowupPerm hr8 _ σ hgp_p,
      DelPezzoWeylWord.eval_perm]
    exact image_delPezzoLine_complexPlaneBlowupCongr hr8 hgp_p
      (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp (.perm σ w)) _ _
  | cremona hr3 w ih =>
    let hgp_w := isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w
    let A := cremonaFrameEquiv hr3 hgp_w
    let hA := cremonaFrameEquiv_spec hr3 hgp_w
    have hgp_c : IsInDelPezzoGeneralPosition (cremonaPtsEmb hr3 hgp_w A hA) := by
      rw [show (cremonaPtsEmb hr3 hgp_w A hA : Fin r → ℙ²) = cremonaConfig A (weylWordPts hr8 hgp w)
        from funext (cremonaPtsEmb_apply hr3 hgp_w A hA)]
      exact hgp_w.cremonaConfig hr3 hr8 A hA
    rw [weylWordBlowupEquiv_cremona_eq]
    simp only [Diffeomorph.coe_trans, Set.image_comp, ih]
    rw [image_delPezzoLine_cremonaBlowupEquiv hr3 hr8 hgp_w A hA hgp_c,
      DelPezzoWeylWord.eval_cremona]
    exact image_delPezzoLine_complexPlaneBlowupCongr hr8 hgp_c
      (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp (.cremona hr3 w)) _ _

end WeylEquivariance

end AlgebraicGeometry
