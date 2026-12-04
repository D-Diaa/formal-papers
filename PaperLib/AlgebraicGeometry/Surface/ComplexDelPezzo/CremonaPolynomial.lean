module

public import PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.CremonaPolynomialBase
public import PaperLib.AlgebraicGeometry.Surface.DelPezzo.Conic

/-!
# Framed Cremona Transforms, General Position Preservation, and Divisor Dimensions

Transporting the coordinate-torus Cremona strict-transform isomorphism by projective linear frames
$A \in \mathrm{GL}_3(\mathbb{C})$ establishes linear isomorphisms
$V_p(d, m) \simeq V_{\mathrm{Cr}_A(p)}(d', m')$, proves that del Pezzo general position
($3 \le r \le 8$) is preserved under quadratic Cremona transformations, and computes
$\dim_{\mathbb{C}} V_p(d, m) = 1$ for $(-1)$-classes ($d \ge 1$) and
$\dim_{\mathbb{C}} V_p(d, m) = 2$ for conic bundle classes by Noether descent.

## Main declarations

* `AlgebraicGeometry.cremonaConfig`, `AlgebraicGeometry.exists_cremonaFrameEquiv`,
  `AlgebraicGeometry.cremonaFrameEquiv`, `AlgebraicGeometry.cremonaConfigPolyEquiv`,
  `AlgebraicGeometry.finrank_polyMultiplicitySpace_cremonaConfig`.
* `AlgebraicGeometry.isInCoordTorus_of_isInDelPezzoGeneralPosition_stdThreePoints`,
  `AlgebraicGeometry.isInDelPezzoGeneralPosition_stdCremonaPoints`,
  `AlgebraicGeometry.IsInDelPezzoGeneralPosition.cremonaConfig`,
  `AlgebraicGeometry.IsInDelPezzoGeneralPosition.cremonaConfig_cremonaFrameEquiv`.
* `AlgebraicGeometry.finrank_polyMultiplicitySpace_of_isDelPezzoMinusOne`,
  `AlgebraicGeometry.finrank_polyMultiplicitySpace_minusOne_eq_one`,
  `AlgebraicGeometry.finrank_polyMultiplicitySpace_of_isDelPezzoConicClass`,
  `AlgebraicGeometry.finrank_polyMultiplicitySpace_conic_eq_two`,
  `AlgebraicGeometry.explicitGeneralPositionEight_cremona_nonvacuity`.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace AlgebraicGeometry

section GeneralPositionAndFinrank

/-- Quadratic Cremona point-configuration transform with respect to a frame
$A \in \mathrm{GL}_3(\mathbb{C})$, fixing indices $i < 3$ and sending $p_i$ ($i \ge 3$) to
$(A \circ \mathrm{Cr} \circ A^{-1})(p_i)$. -/
noncomputable def cremonaConfig {r : ℕ} (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) (i : Fin r) : ℙ ℂ (Fin 3 → ℂ) :=
  if i.1 < 3 then pts i
  else Projectivization.map A.toLinearMap A.injective
    (cremonaPoint (Projectivization.map A.symm.toLinearMap A.symm.injective (pts i)))

/-- Definitional unfolding of `cremonaConfig`. -/
theorem cremonaConfig_def {r : ℕ} (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) (i : Fin r) :
    cremonaConfig A pts i =
      if i.1 < 3 then pts i
      else Projectivization.map A.toLinearMap A.injective
        (cremonaPoint (Projectivization.map A.symm.toLinearMap A.symm.injective (pts i))) := by
  rfl

@[simp, grind =] theorem cremonaConfig_of_lt {r : ℕ} (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) {i : Fin r} (hi : i.1 < 3) :
    cremonaConfig A pts i = pts i :=
  ite_eq_left hi

@[simp, grind =] theorem cremonaConfig_of_ge {r : ℕ} (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) {i : Fin r} (hi : 3 ≤ i.1) :
    cremonaConfig A pts i =
      Projectivization.map A.toLinearMap A.injective
        (cremonaPoint (Projectivization.map A.symm.toLinearMap A.symm.injective (pts i))) :=
  ite_eq_right (not_lt.mpr hi)

/-- `cremonaConfig A pts` conjugates `stdCremonaPoints` by `Projectivization.map A`. -/
theorem cremonaConfig_eq_map_stdCremonaPoints {r : ℕ} (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) :
    cremonaConfig A pts =
      Projectivization.map A.toLinearMap A.injective ∘
        stdCremonaPoints (Projectivization.map A.symm.toLinearMap A.symm.injective ∘ pts) := by
  ext i
  by_cases hi : i.1 < 3
  · simp only [cremonaConfig_of_lt A pts hi, Function.comp_apply, stdCremonaPoints_of_lt _ hi]
    induction pts i using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
  · have hge : 3 ≤ i.1 := not_lt.mp hi
    simp [hge]

@[simp, grind =] theorem cremonaConfig_refl {r : ℕ} (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) :
    cremonaConfig (LinearEquiv.refl ℂ (Fin 3 → ℂ)) pts = stdCremonaPoints pts := by
  ext i
  by_cases hi : i.1 < 3
  · simp [hi]
  · have hge : 3 ≤ i.1 := not_lt.mp hi
    simp only [cremonaConfig_of_ge _ _ hge, stdCremonaPoints_of_ge _ hge]
    have hmap : ∀ p : ℙ ℂ (Fin 3 → ℂ),
        Projectivization.map (LinearEquiv.refl ℂ (Fin 3 → ℂ)).toLinearMap
          (LinearEquiv.refl ℂ (Fin 3 → ℂ)).injective p = p := fun p ↦ by
      induction p using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
    rw [LinearEquiv.refl_symm, hmap, hmap]

/-- Existence of a linear frame $A \in \mathrm{GL}_3(\mathbb{C})$ sending `stdThreePoints k` to
`pts ⟨k, _⟩` ($k = 0, 1, 2$) for any configuration in del Pezzo general position with $r \ge 3$. -/
theorem exists_cremonaFrameEquiv {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (hgp : IsInDelPezzoGeneralPosition pts) :
    ∃ A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ),
      ∀ k : Fin 3,
        Projectivization.map A.toLinearMap A.injective (stdThreePoints k) =
          pts ⟨k.1, by omega⟩ := by
  let ι : Fin 3 ↪ Fin r :=
    ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hli := hgp.linearIndependent_three ι
  let b : Module.Basis (Fin 3) ℂ (Fin 3 → ℂ) :=
    Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Module.finrank_fin_fun, Fintype.card_fin])).ge
  let A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) := (Pi.basisFun ℂ (Fin 3)).equiv b (Equiv.refl _)
  refine ⟨A, fun k ↦ ?_⟩
  rw [stdThreePoints_def, Projectivization.map_mk]
  have hAk : A (Pi.single k 1) = (pts ⟨k.1, by omega⟩).rep := by
    have h1 : A (Pi.single k 1) = (pts (ι k)).rep := by
      rw [← Pi.basisFun_apply ℂ (Fin 3) k, (Pi.basisFun ℂ (Fin 3)).equiv_apply]
      simp [b]
    exact h1
  have hv_ne : (Pi.single k 1 : Fin 3 → ℂ) ≠ 0 :=
    fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h k)
  have hmk : Projectivization.mk ℂ (A (Pi.single k 1))
      (fun h ↦ hv_ne (A.injective (h.trans (map_zero A).symm))) =
      Projectivization.mk ℂ (pts ⟨k.1, by omega⟩).rep (pts ⟨k.1, by omega⟩).rep_ne_zero := by
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨1, by rw [one_smul, hAk]⟩
  exact hmk.trans (Projectivization.mk_rep _)

/-- Canonical chosen frame $A \in \mathrm{GL}_3(\mathbb{C})$ sending `stdThreePoints k` to
`pts ⟨k, _⟩` ($k = 0, 1, 2$). -/
noncomputable def cremonaFrameEquiv {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (hgp : IsInDelPezzoGeneralPosition pts) :
    (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  Classical.choose (exists_cremonaFrameEquiv hr3 hgp)

/-- Defining vertex-alignment property of `cremonaFrameEquiv`. -/
@[simp, grind =] theorem cremonaFrameEquiv_spec {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin 3) :
    Projectivization.map (cremonaFrameEquiv hr3 hgp).toLinearMap
        (cremonaFrameEquiv hr3 hgp).injective (stdThreePoints k) =
      pts ⟨k.1, by omega⟩ :=
  Classical.choose_spec (exists_cremonaFrameEquiv hr3 hgp) k

/-- Under del Pezzo general position with `pts 0, pts 1, pts 2 = stdThreePoints 0, 1, 2`, every
remaining point `pts j` ($j \ge 3$) lies in the open coordinate torus $U_{\mathrm{tor}}$. -/
theorem isInCoordTorus_of_isInDelPezzoGeneralPosition_stdThreePoints {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (hgp : IsInDelPezzoGeneralPosition pts)
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    {j : Fin r} (hj : 3 ≤ j.1) : IsInCoordTorus (pts j) := by
  rw [isInCoordTorus_def]
  intro k hk0
  let a : Fin 3 := k.succAbove 0
  let b : Fin 3 := k.succAbove 1
  have ha_ne : a ≠ k := Fin.succAbove_ne k 0
  have hb_ne : b ≠ k := Fin.succAbove_ne k 1
  have hab : a ≠ b := fun h ↦ by
    have := Fin.succAbove_right_injective h
    simp at this
  let ι : Fin 3 ↪ Fin r :=
    ⟨![⟨a.1, by omega⟩, ⟨b.1, by omega⟩, j], fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp [Fin.ext_iff] at hxy hab ⊢ <;> omega⟩
  have hι0 : pts (ι 0) = stdThreePoints a := by
    change pts ⟨a.1, by omega⟩ = stdThreePoints a; exact hstd a
  have hι1 : pts (ι 1) = stdThreePoints b := by
    change pts ⟨b.1, by omega⟩ = stdThreePoints b; exact hstd b
  have hι2 : pts (ι 2) = pts j := rfl
  have hX0 := hgp.no_three_collinear ι (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X ℂ k)
    fun m ↦ match m with
      | 0 => by
        rw [← projPolyVanishes_iff_eval_rep (MvPolynomial.isHomogeneous_X ℂ k), hι0,
          stdThreePoints_def,
          projPolyVanishes_mk_iff_of_isHomogeneous (MvPolynomial.isHomogeneous_X ℂ k)]
        simp [Pi.single_eq_of_ne ha_ne.symm]
      | 1 => by
        rw [← projPolyVanishes_iff_eval_rep (MvPolynomial.isHomogeneous_X ℂ k), hι1,
          stdThreePoints_def,
          projPolyVanishes_mk_iff_of_isHomogeneous (MvPolynomial.isHomogeneous_X ℂ k)]
        simp [Pi.single_eq_of_ne hb_ne.symm]
      | 2 => by
        rw [hι2, MvPolynomial.eval_X]
        exact hk0
  exact MvPolynomial.X_ne_zero k hX0

/-- Linear isomorphism $V_p(d, m) \xrightarrow{\sim} V_{\mathrm{Cr}_A(p)}(d', m')$ for any
general-position configuration $p$ and vertex-aligning frame $A \in \mathrm{GL}_3(\mathbb{C})$. -/
noncomputable def cremonaConfigPolyEquiv {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (hgp : IsInDelPezzoGeneralPosition pts)
    (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) =
        pts ⟨k.1, by omega⟩)
    {d d' : ℕ} {m m' : Fin r → ℕ}
    (hrefl : delPezzoCremonaEquiv r hr3 ((d : ℤ), fun i ↦ -(m i : ℤ)) =
      ((d' : ℤ), fun i ↦ -(m' i : ℤ))) :
    polyMultiplicitySpace pts d m ≃ₗ[ℂ]
      polyMultiplicitySpace (cremonaConfig A pts) d' m' := by
  let q : Fin r → ℙ ℂ (Fin 3 → ℂ) :=
    Projectivization.map A.symm.toLinearMap A.symm.injective ∘ pts
  have hstd_q : ∀ k : Fin 3, q ⟨k.1, by omega⟩ = stdThreePoints k := fun k ↦ by
    dsimp [q]
    rw [← hA k]
    induction stdThreePoints k using Projectivization.ind with
    | h v hv => simp [Projectivization.map_mk]
  have hgp_q : IsInDelPezzoGeneralPosition q := hgp.map_linearEquiv A.symm
  have htor_q : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (q j) := fun j hj ↦
    isInCoordTorus_of_isInDelPezzoGeneralPosition_stdThreePoints hr3 hgp_q hstd_q hj
  exact (polyMultiplicitySpaceLinearEquiv A.symm pts d m).trans
    ((stdCremonaPolyEquiv hr3 hstd_q htor_q hrefl).trans
      ((polyMultiplicitySpaceLinearEquiv A (stdCremonaPoints q) d' m').trans
        (LinearEquiv.ofEq _ _
          (congrArg (fun p ↦ polyMultiplicitySpace p d' m')
            (cremonaConfig_eq_map_stdCremonaPoints A pts).symm))))

/-- Dimension equality $\dim_{\mathbb{C}} V_p(d, m) =
\dim_{\mathbb{C}} V_{\mathrm{Cr}_A(p)}(d', m')$ under a framed Cremona reflection. -/
theorem finrank_polyMultiplicitySpace_cremonaConfig {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (hgp : IsInDelPezzoGeneralPosition pts)
    (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) =
        pts ⟨k.1, by omega⟩)
    {d d' : ℕ} {m m' : Fin r → ℕ}
    (hrefl : delPezzoCremonaEquiv r hr3 ((d : ℤ), fun i ↦ -(m i : ℤ)) =
      ((d' : ℤ), fun i ↦ -(m' i : ℤ))) :
    Module.finrank ℂ (polyMultiplicitySpace pts d m) =
      Module.finrank ℂ (polyMultiplicitySpace (cremonaConfig A pts) d' m') :=
  (cremonaConfigPolyEquiv hr3 hgp A hA hrefl).finrank_eq

private lemma finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℤ) * (∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have hrow : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℤ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := fun i _ ↦ by
      rw [Finset.sum_congr rfl fun j _ ↦ show (f i - f j) ^ 2 =
          f i ^ 2 - 2 * f i * f j + f j ^ 2 by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      show ∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    ring
  linarith

private lemma eq_sum_eval_single_smul_X_of_isHomogeneous_one {F : MvPolynomial (Fin 3) ℂ}
    (hF : F.IsHomogeneous 1) :
    F = ∑ k : Fin 3, MvPolynomial.eval (Pi.single k 1) F • MvPolynomial.X k := by
  have hcomp : MvPolynomial.homogeneousComponent 1 F = F := by
    ext s
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hs
    · rfl
    · symm
      exact hF.coeff_eq_zero hs
  conv_lhs => rw [← hcomp, MvPolynomial.homogeneousComponent_one_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hF.coeff_single_eq_eval k]

private lemma root_pos_coords_bounds {r : ℕ} (hr8 : r ≤ 8) {d : ℤ} {a : Fin r → ℤ}
    (hα : IsDelPezzoRoot r (d, a)) (hd1 : 1 ≤ d) :
    d ≤ 3 ∧ (∀ i : Fin r, -2 ≤ a i ∧ a i ≤ 0) ∧ (d ≤ 2 → ∀ i : Fin r, -1 ≤ a i) ∧
      (2 ≤ d → ∀ i j : Fin r, i ≠ j → 0 ≤ d + a i + a j) := by
  have hd3 : d ≤ 3 := (abs_le.mp (abs_degree_le_three_of_isDelPezzoRoot hr8 hα)).2
  obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoRoot hα
  have hquad : ∀ i : Fin r, 2 * d ^ 2 + 6 * d * a i + 8 * a i ^ 2 ≤ 14 := fun i ↦ by
    let s := Finset.univ.erase i
    have hcs := finset_sq_sum_le_card_mul_sum_sq s a
    have hsum1 : ∑ x ∈ s, a x = -3 * d - a i := by
      have h1 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
      dsimp [s]; omega
    have hsum2 : ∑ x ∈ s, a x ^ 2 = d ^ 2 + 2 - a i ^ 2 := by
      have h2 := Finset.add_sum_erase Finset.univ (fun x ↦ a x ^ 2) (Finset.mem_univ i)
      dsimp [s]; omega
    have hnn : 0 ≤ ∑ x ∈ s, a x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg (a x)
    have hsc_nat : s.card ≤ 7 := by
      have hc := Finset.card_erase_of_mem (Finset.mem_univ i)
      have hpos := Fin.pos i
      rw [Finset.card_fin] at hc; dsimp [s]; omega
    have hsc : (s.card : ℤ) ≤ 7 := by exact_mod_cast hsc_nat
    have hmul : (s.card : ℤ) * ∑ x ∈ s, a x ^ 2 ≤ 7 * ∑ x ∈ s, a x ^ 2 :=
      mul_le_mul_of_nonneg_right hsc hnn
    rw [hsum1] at hcs; rw [hsum2] at hmul; nlinarith
  have hbounds : ∀ i : Fin r, -2 ≤ a i ∧ a i ≤ 0 := fun i ↦ by
    have hq := hquad i
    have hsq4 : a i ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (2 * d + 3 * a i)]
    exact ⟨by nlinarith, by nlinarith⟩
  have hd2_m1 : d ≤ 2 → ∀ i : Fin r, -1 ≤ a i := fun hd2 i ↦ by
    have hq := hquad i
    have hb := hbounds i
    by_contra! hlt
    have hai : a i = -2 := by omega
    rw [hai] at hq
    nlinarith [sq_nonneg (d - 3)]
  refine ⟨hd3, hbounds, hd2_m1, fun hd2 i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hd2 with rfl | hd3_lt
  · have hi := hd2_m1 (by omega) i
    have hj := hd2_m1 (by omega) j
    omega
  · obtain rfl : d = 3 := by omega
    have hi := (hbounds i).1
    have hj := (hbounds j).1
    by_contra! hneg
    have hai : a i = -2 := by omega
    have haj : a j = -2 := by omega
    let s := (Finset.univ.erase i).erase j
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hsum1 : ∑ x ∈ s, a x = -5 := by
      have h1 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase (Finset.univ.erase i) a hjmem
      dsimp [s]; omega
    have hsum2 : ∑ x ∈ s, a x ^ 2 = 3 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun x ↦ a x ^ 2) (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase (Finset.univ.erase i) (fun x ↦ a x ^ 2) hjmem
      dsimp [s]
      rw [hs2, hai] at h1
      rw [haj] at h2
      linarith
    have hsc_nat : s.card ≤ 6 := by
      have hc1 := Finset.card_erase_of_mem hjmem
      have hc2 := Finset.card_erase_of_mem (Finset.mem_univ i)
      rw [Finset.card_fin] at hc2
      have : 2 ≤ r := by
        by_contra! hr1
        have hlt1 : i.1 < 1 := by omega
        have hlt2 : j.1 < 1 := by omega
        exact hij (Fin.ext (by omega))
      dsimp [s]; omega
    have hsc : (s.card : ℤ) ≤ 6 := by exact_mod_cast hsc_nat
    have hcs := finset_sq_sum_le_card_mul_sum_sq s a
    rw [hsum1, hsum2] at hcs
    omega

/-- Preservation of del Pezzo general position under `stdCremonaPoints` for $3 \le r \le 8$ when
`pts 0, pts 1, pts 2` are the standard coordinate vertices. -/
theorem isInDelPezzoGeneralPosition_stdCremonaPoints {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (hgp : IsInDelPezzoGeneralPosition pts)
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k) :
    IsInDelPezzoGeneralPosition (stdCremonaPoints pts) := by
  let q' := stdCremonaPoints pts
  have htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j) := fun j hj ↦
    isInCoordTorus_of_isInDelPezzoGeneralPosition_stdThreePoints hr3 hgp hstd hj
  have hstd' : ∀ k : Fin 3, q' ⟨k.1, by omega⟩ = stdThreePoints k := fun k ↦ by
    dsimp [q']; rw [stdCremonaPoints_of_lt pts k.isLt, hstd k]
  have htor' : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (q' j) := fun j hj ↦ by
    dsimp [q']; rw [stdCremonaPoints_of_ge pts hj]; exact (htor j hj).cremonaPoint
  have hinv : stdCremonaPoints q' = pts := stdCremonaPoints_stdCremonaPoints htor
  have hinj' : Function.Injective q' := fun i j hij ↦ by
    by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
    · dsimp [q'] at hij
      rw [stdCremonaPoints_of_lt pts hi, stdCremonaPoints_of_lt pts hj] at hij
      exact hgp.injective hij
    · exfalso
      have hge : 3 ≤ j.1 := not_lt.mp hj
      dsimp [q'] at hij
      rw [stdCremonaPoints_of_lt pts hi, stdCremonaPoints_of_ge pts hge,
        show i = ⟨(⟨i.1, hi⟩ : Fin 3).1, by omega⟩ from rfl, hstd ⟨i.1, hi⟩] at hij
      exact cremonaPoint_ne_stdThreePoints (htor j hge) ⟨i.1, hi⟩ hij.symm
    · exfalso
      have hge : 3 ≤ i.1 := not_lt.mp hi
      dsimp [q'] at hij
      rw [stdCremonaPoints_of_ge pts hge, stdCremonaPoints_of_lt pts hj,
        show j = ⟨(⟨j.1, hj⟩ : Fin 3).1, by omega⟩ from rfl, hstd ⟨j.1, hj⟩] at hij
      exact cremonaPoint_ne_stdThreePoints (htor i hge) ⟨j.1, hj⟩ hij
    · have hi3 : 3 ≤ i.1 := not_lt.mp hi
      have hj3 : 3 ≤ j.1 := not_lt.mp hj
      dsimp [q'] at hij
      rw [stdCremonaPoints_of_ge pts hi3, stdCremonaPoints_of_ge pts hj3] at hij
      have h_eq := congrArg cremonaPoint hij
      rw [cremonaPoint_cremonaPoint_of_isInCoordTorus (htor i hi3),
        cremonaPoint_cremonaPoint_of_isInCoordTorus (htor j hj3)] at h_eq
      exact hgp.injective h_eq
  rw [isInDelPezzoGeneralPosition_iff_no_effective_root hr8 hinj']
  intro α' hα' hd'1 F' hF' hmult'
  rcases α' with ⟨d', a'⟩
  dsimp only at hd'1 hF' hmult'
  obtain ⟨hd'3, hb', hd'2_m1, hpair_ge⟩ := root_pos_coords_bounds hr8 hα' hd'1
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  let i₂ : Fin r := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  by_cases href_pos : 1 ≤ 2 * d' + a' i₀ + a' i₁ + a' i₂
  · have hpair01 : 0 ≤ d' + a' i₀ + a' i₁ := by
      rcases eq_or_lt_of_le hd'1 with rfl | hd'2
      · have := (hb' i₂).2; omega
      · exact hpair_ge (by omega) i₀ i₁ h01
    have hpair02 : 0 ≤ d' + a' i₀ + a' i₂ := by
      rcases eq_or_lt_of_le hd'1 with rfl | hd'2
      · have := (hb' i₁).2; omega
      · exact hpair_ge (by omega) i₀ i₂ h02
    have hpair12 : 0 ≤ d' + a' i₁ + a' i₂ := by
      rcases eq_or_lt_of_le hd'1 with rfl | hd'2
      · have := (hb' i₀).2; omega
      · exact hpair_ge (by omega) i₁ i₂ h12
    let α := delPezzoCremonaEquiv r hr3 (d', a')
    have hα : IsDelPezzoRoot r α :=
      (isDelPezzoRoot_of_mem_delPezzoWeylGroup_iff
        (delPezzoCremonaEquiv_mem_delPezzoWeylGroup r hr3) (d', a')).mpr hα'
    have hform : delPezzoForm r (d', a') (cremonaRoot r i₀ i₁ i₂) =
        d' + a' i₀ + a' i₁ + a' i₂ := by
      have hroot_lin : cremonaRoot r i₀ i₁ i₂ =
          delPezzoHyperplane r - delPezzoExceptional r i₀ -
            delPezzoExceptional r i₁ - delPezzoExceptional r i₂ := by
        ext; · simp
        · rename_i x; simp [cremonaRoot_snd, sub_eq_add_neg, add_assoc]
      have hE : ∀ x : Fin r, delPezzoForm r (d', a') (delPezzoExceptional r x) = -a' x :=
        fun x ↦ by
          rw [delPezzoForm_apply, delPezzoExceptional_fst, delPezzoExceptional_snd,
            Finset.sum_eq_single x (fun b _ hbx ↦ by simp [hbx])
              (fun hx ↦ (hx (Finset.mem_univ x)).elim)]
          simp
      rw [hroot_lin, map_sub, map_sub, map_sub, hE, hE, hE]
      simp [delPezzoForm_apply]
    have hd_val : α.1 = 2 * d' + a' i₀ + a' i₁ + a' i₂ := by
      simp only [α, delPezzoCremonaEquiv_apply, cremonaReflection_apply, Prod.fst_add,
        Prod.smul_fst, cremonaRoot_fst, smul_eq_mul, mul_one, i₀, i₁, i₂]
      rw [hform]; ring
    have hd1 : 1 ≤ α.1 := by omega
    obtain ⟨_, hb_α, _, _⟩ := root_pos_coords_bounds hr8 hα hd1
    let m' : Fin r → ℕ := fun i ↦ (-a' i).toNat
    let m : Fin r → ℕ := fun i ↦ (-α.2 i).toNat
    have hrefl_eq :
        delPezzoCremonaEquiv r hr3 ((d'.toNat : ℤ), fun i ↦ -(m' i : ℤ)) =
          ((α.1.toNat : ℤ), fun i ↦ -(m i : ℤ)) := by
      have h_lhs : ((d'.toNat : ℤ), fun i ↦ -(m' i : ℤ)) = (d', a') := by
        ext
        · omega
        · rename_i i; have := (hb' i).2; dsimp [m']; omega
      have hα_le : ∀ i : Fin r, α.2 i ≤ 0 := fun i ↦ by simpa [α] using (hb_α i).2
      have h_rhs : ((α.1.toNat : ℤ), fun i ↦ -(m i : ℤ)) = α := by
        ext
        · change (α.1.toNat : ℤ) = α.1
          exact Int.toNat_of_nonneg (by omega)
        · rename_i i
          change -(((-α.2 i).toNat : ℕ) : ℤ) = α.2 i
          rw [Int.toNat_of_nonneg (neg_nonneg.mpr (hα_le i))]; ring
      rw [h_lhs, h_rhs]
    let e := stdCremonaPolyEquiv hr3 hstd' htor' hrefl_eq
    let elem' : polyMultiplicitySpace q' d'.toNat m' :=
      ⟨F', mem_polyMultiplicitySpace_iff.mpr ⟨hF', hmult'⟩⟩
    have he_mem := mem_polyMultiplicitySpace_iff.mp (e elem').2
    have hF_hom : (e elem').1.IsHomogeneous α.1.toNat := he_mem.1
    have hF_mult : ∀ i : Fin r, HasProjMultiplicityAtLeast (e elem').1 (pts i) (m i) :=
      fun i ↦ by simpa [hinv] using he_mem.2 i
    have helem0 : (e elem').1 = 0 :=
      (isInDelPezzoGeneralPosition_iff_no_effective_root hr8 hgp.injective).mp hgp α hα hd1
        (e elem').1 hF_hom hF_mult
    have hzero : elem' = 0 := e.injective (by rw [map_zero]; exact Subtype.ext helem0)
    exact congrArg Subtype.val hzero
  · have hd'1_eq : d' = 1 := by
      by_contra hne
      have hd'2 : 2 ≤ d' := by omega
      have h01' := hpair_ge hd'2 i₀ i₁ h01
      have h02' := hpair_ge hd'2 i₀ i₂ h02
      have h12' := hpair_ge hd'2 i₁ i₂ h12
      omega
    subst hd'1_eq
    have hF'1 : F'.IsHomogeneous 1 := by simpa using hF'
    have hexp := eq_sum_eval_single_smul_X_of_isHomogeneous_one hF'1
    have hm1_all : ∀ i : Fin r, -1 ≤ a' i ∧ a' i ≤ 0 := fun i ↦
      ⟨hd'2_m1 (by omega) i, (hb' i).2⟩
    have hc_zero_of_neg : ∀ k : Fin 3, a' ⟨k.1, by omega⟩ = -1 →
        MvPolynomial.eval (Pi.single k 1) F' = 0 := fun k hk ↦ by
      have hm_k := hmult' ⟨k.1, by omega⟩
      rw [hk, show (-(-1 : ℤ)).toNat = 1 by decide, hasProjMultiplicityAtLeast_one_iff,
        hstd' k, stdThreePoints_def, projPolyVanishes_mk_iff_of_isHomogeneous hF'1] at hm_k
      exact hm_k
    obtain ⟨hs1, _⟩ := sum_and_sum_sq_of_isDelPezzoRoot hα'
    have hsum3 : a' i₀ + a' i₁ + a' i₂ ≤ -2 := by omega
    by_cases hsum_eq3 : a' i₀ + a' i₁ + a' i₂ = -3
    · have hc0 : ∀ k : Fin 3, MvPolynomial.eval (Pi.single k 1) F' = 0 := fun k ↦ by
        apply hc_zero_of_neg k
        have := hm1_all i₀; have := hm1_all i₁; have := hm1_all i₂
        fin_cases k <;> dsimp [i₀, i₁, i₂] at * <;> omega
      rw [hexp]
      simp [hc0]
    · have hsum_eq2 : a' i₀ + a' i₁ + a' i₂ = -2 := by
        have := hm1_all i₀; have := hm1_all i₁; have := hm1_all i₂; omega
      have hex_j : ∃ j : Fin r, 3 ≤ j.1 ∧ a' j = -1 := by
        by_contra! hall_ge3
        have hall0 : ∀ j : Fin r, 3 ≤ j.1 → a' j = 0 := fun j hj ↦ by
          have := hm1_all j; have := hall_ge3 j hj; omega
        let t : Finset (Fin r) := {i₀, i₁, i₂}
        have hsub : ∑ x : Fin r, a' x = ∑ x ∈ t, a' x := by
          refine (Finset.sum_subset (Finset.subset_univ t) fun x _ hxt ↦ ?_).symm
          apply hall0 x
          by_contra! hlt3
          have : x = i₀ ∨ x = i₁ ∨ x = i₂ := by
            rcases x with ⟨xv, hxv⟩
            interval_cases xv
            · left; rfl
            · right; left; rfl
            · right; right; rfl
          rcases this with rfl | rfl | rfl <;> simp [t] at hxt
        have ht_sum : ∑ x ∈ t, a' x = a' i₀ + a' i₁ + a' i₂ := by
          simp [t, h01, h02, h12, add_assoc]
        omega
      obtain ⟨j, hj3, haj⟩ := hex_j
      have hvan_j : MvPolynomial.eval (q' j).rep F' = 0 := by
        have hm_j := hmult' j
        rw [haj, show (-(-1 : ℤ)).toNat = 1 by decide, hasProjMultiplicityAtLeast_one_iff,
          projPolyVanishes_iff_eval_rep hF'1] at hm_j
        exact hm_j
      have hex_k₀ : ∃ k₀ : Fin 3, a' ⟨k₀.1, by omega⟩ = 0 ∧
          ∀ k : Fin 3, k ≠ k₀ → a' ⟨k.1, by omega⟩ = -1 := by
        have := hm1_all i₀; have := hm1_all i₁; have := hm1_all i₂
        by_cases h0 : a' i₀ = 0
        · refine ⟨0, h0, fun k hk ↦ ?_⟩
          fin_cases k <;> simp at hk <;> dsimp [i₀, i₁, i₂] at * <;> omega
        · by_cases h1 : a' i₁ = 0
          · refine ⟨1, h1, fun k hk ↦ ?_⟩
            fin_cases k <;> simp at hk <;> dsimp [i₀, i₁, i₂] at * <;> omega
          · refine ⟨2, by dsimp [i₀, i₁, i₂] at *; omega, fun k hk ↦ ?_⟩
            fin_cases k <;> simp at hk <;> dsimp [i₀, i₁, i₂] at * <;> omega
      obtain ⟨k₀, _, hk_neg⟩ := hex_k₀
      have hF'_single : F' = MvPolynomial.eval (Pi.single k₀ 1) F' • MvPolynomial.X k₀ := by
        conv_lhs => rw [hexp]
        exact Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hc_zero_of_neg k (hk_neg k hk)])
          (fun h ↦ (h (Finset.mem_univ k₀)).elim)
      rw [hF'_single, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X] at hvan_j
      have hck0 : MvPolynomial.eval (Pi.single k₀ 1) F' = 0 :=
        (mul_eq_zero.mp hvan_j).resolve_right ((isInCoordTorus_def (q' j)).mp (htor' j hj3) k₀)
      rw [hF'_single, hck0, zero_smul]

/-- Theorem (`\label{thm:cdp-cremona-biholomorph}`(i)): For $3 \le r \le 8$, if `pts` lies in
del Pezzo general position and $A \in \mathrm{GL}_3(\mathbb{C})$ sends `stdThreePoints k` to
`pts ⟨k, _⟩` ($k = 0, 1, 2$), then `cremonaConfig A pts` lies in del Pezzo general position. -/
theorem IsInDelPezzoGeneralPosition.cremonaConfig {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (hgp : IsInDelPezzoGeneralPosition pts)
    (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) =
        pts ⟨k.1, by omega⟩) :
    IsInDelPezzoGeneralPosition (AlgebraicGeometry.cremonaConfig A pts) := by
  rw [cremonaConfig_eq_map_stdCremonaPoints A pts]
  refine (isInDelPezzoGeneralPosition_stdCremonaPoints hr3 hr8
    (hgp.map_linearEquiv A.symm) fun k ↦ ?_).map_linearEquiv A
  simp only [Function.comp_apply, ← hA k]
  induction stdThreePoints k using Projectivization.ind with
  | h v hv => simp [Projectivization.map_mk]

/-- Specialization of `IsInDelPezzoGeneralPosition.cremonaConfig` to `cremonaFrameEquiv`. -/
theorem IsInDelPezzoGeneralPosition.cremonaConfig_cremonaFrameEquiv {r : ℕ}
    (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (hgp : IsInDelPezzoGeneralPosition pts) :
    IsInDelPezzoGeneralPosition
      (AlgebraicGeometry.cremonaConfig (cremonaFrameEquiv hr3 hgp) pts) :=
  hgp.cremonaConfig hr3 hr8 (cremonaFrameEquiv hr3 hgp) (cremonaFrameEquiv_spec hr3 hgp)

private lemma exists_frame_two_points {p₀ p₁ : ℙ ℂ (Fin 3 → ℂ)} (hne : p₀ ≠ p₁) :
    ∃ A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ),
      Projectivization.map A.toLinearMap A.injective (stdThreePoints 0) = p₀ ∧
        Projectivization.map A.toLinearMap A.injective (stdThreePoints 1) = p₁ := by
  let v2 : Fin 2 → Fin 3 → ℂ := ![p₀.rep, p₁.rep]
  have hli2 : LinearIndependent ℂ v2 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    dsimp [v2] at hc
    by_cases hc0 : c 0 = 0
    · rw [hc0, zero_smul, zero_add] at hc
      have hc1 : c 1 = 0 := (smul_eq_zero.mp hc).resolve_right p₁.rep_ne_zero
      intro i; fin_cases i <;> assumption
    · exfalso
      have hc1 : c 1 ≠ 0 := fun h1 ↦ by
        rw [h1, zero_smul, add_zero] at hc
        exact hc0 ((smul_eq_zero.mp hc).resolve_right p₀.rep_ne_zero)
      let u : ℂˣ := Units.mk0 (-(c 0)⁻¹ * c 1)
        (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc0)) hc1)
      have hu : u • p₁.rep = p₀.rep := by
        ext j
        have hj := congrFun hc j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj
        simp only [u, Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
        calc -(c 0)⁻¹ * c 1 * p₁.rep j = (c 0)⁻¹ * (-(c 1 * p₁.rep j)) := by ring
          _ = (c 0)⁻¹ * (c 0 * p₀.rep j) := by rw [show -(c 1 * p₁.rep j) = c 0 * p₀.rep j by
                linear_combination -hj]
          _ = p₀.rep j := inv_mul_cancel_left₀ hc0 _
      exact hne (by rw [← p₀.mk_rep, ← p₁.mk_rep, Projectivization.mk_eq_mk_iff]; exact ⟨u, hu⟩)
  let S := Submodule.span ℂ (Set.range v2)
  have hex_k : ∃ k : Fin 3, (Pi.single k 1 : Fin 3 → ℂ) ∉ S := by
    by_contra! hall
    have htop : S = ⊤ := top_unique fun x _ ↦ by
      rw [show x = ∑ k : Fin 3, x k • Pi.single k 1 by ext j; simp [Pi.single_apply]]
      exact Submodule.sum_mem S fun k _ ↦ S.smul_mem (x k) (hall k)
    have hle : Module.finrank ℂ S ≤ Fintype.card (Fin 2) := by
      have h1 : Module.finrank ℂ S ≤ (Set.range v2).toFinset.card := finrank_span_le_card _
      have h2 : (Set.range v2).toFinset.card ≤ Fintype.card (Fin 2) := by
        rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
      exact h1.trans h2
    rw [htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at hle
    omega
  obtain ⟨k, hk_not⟩ := hex_k
  let v3 : Fin 3 → Fin 3 → ℂ := ![p₀.rep, p₁.rep, Pi.single k 1]
  have hli3 : LinearIndependent ℂ v3 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    dsimp [v3] at hc
    have hc2 : c 2 = 0 := by
      by_contra hc2_ne
      apply hk_not
      have hmem : -(c 2)⁻¹ • (c 0 • p₀.rep + c 1 • p₁.rep) ∈ S :=
        S.smul_mem _ (S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
          (S.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)))
      have heq : (Pi.single k 1 : Fin 3 → ℂ) = -(c 2)⁻¹ • (c 0 • p₀.rep + c 1 • p₁.rep) := by
        ext j
        have hj := congrFun hc j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
        calc (Pi.single k 1 : Fin 3 → ℂ) j
            = (c 2)⁻¹ * (c 2 * (Pi.single k 1 : Fin 3 → ℂ) j) :=
                (inv_mul_cancel_left₀ hc2_ne _).symm
          _ = (c 2)⁻¹ * (-(c 0 * p₀.rep j + c 1 * p₁.rep j)) := by
                rw [show c 2 * (Pi.single k 1 : Fin 3 → ℂ) j =
                  -(c 0 * p₀.rep j + c 1 * p₁.rep j) by linear_combination hj]
          _ = -(c 2)⁻¹ * (c 0 * p₀.rep j + c 1 * p₁.rep j) := by ring
      rwa [heq]
    rw [hc2, zero_smul, add_zero] at hc
    have hc01 := Fintype.linearIndependent_iff.mp hli2 ![c 0, c 1] (by
      rw [Fin.sum_univ_two]; exact hc)
    intro i; fin_cases i <;> [exact hc01 0; exact hc01 1; exact hc2]
  let b : Module.Basis (Fin 3) ℂ (Fin 3 → ℂ) :=
    Module.Basis.mk hli3 (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli3, Module.finrank_fin_fun, Fintype.card_fin])).ge
  let A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) := (Pi.basisFun ℂ (Fin 3)).equiv b (Equiv.refl _)
  have hA0 : A (Pi.single 0 1) = p₀.rep := by
    rw [← Pi.basisFun_apply ℂ (Fin 3) 0, (Pi.basisFun ℂ (Fin 3)).equiv_apply]
    simp [b, v3]
  have hA1 : A (Pi.single 1 1) = p₁.rep := by
    rw [← Pi.basisFun_apply ℂ (Fin 3) 1, (Pi.basisFun ℂ (Fin 3)).equiv_apply]
    simp [b, v3]
  refine ⟨A, ?_, ?_⟩
  · rw [stdThreePoints_def, Projectivization.map_mk]
    exact ((Projectivization.mk_eq_mk_iff ℂ _ p₀.rep _ p₀.rep_ne_zero).mpr
      ⟨1, by rw [one_smul]; exact hA0.symm⟩).trans p₀.mk_rep
  · rw [stdThreePoints_def, Projectivization.map_mk]
    exact ((Projectivization.mk_eq_mk_iff ℂ _ p₁.rep _ p₁.rep_ne_zero).mpr
      ⟨1, by rw [one_smul]; exact hA1.symm⟩).trans p₁.mk_rep

private lemma finrank_degree_one_two_points {r : ℕ} (hr2 : 2 ≤ r)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (hne : pts ⟨0, by omega⟩ ≠ pts ⟨1, by omega⟩) :
    Module.finrank ℂ
      (polyMultiplicitySpace pts 1 (fun i ↦ if i.1 < 2 then 1 else 0)) = 1 := by
  obtain ⟨A, hA0, hA1⟩ := exists_frame_two_points hne
  let q : Fin r → ℙ ℂ (Fin 3 → ℂ) :=
    Projectivization.map A.symm.toLinearMap A.symm.injective ∘ pts
  have hpts_eq : Projectivization.map A.toLinearMap A.injective ∘ q = pts := by
    ext i; simp only [q, Function.comp_apply]
    induction pts i using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
  rw [← hpts_eq, finrank_polyMultiplicitySpace_map_linearEquiv]
  have hq0 : q ⟨0, by omega⟩ = stdThreePoints 0 := by
    simp only [q, Function.comp_apply, ← hA0]
    induction stdThreePoints 0 using Projectivization.ind with
    | h v hv => simp [Projectivization.map_mk]
  have hq1 : q ⟨1, by omega⟩ = stdThreePoints 1 := by
    simp only [q, Function.comp_apply, ← hA1]
    induction stdThreePoints 1 using Projectivization.ind with
    | h v hv => simp [Projectivization.map_mk]
  have hspan : polyMultiplicitySpace q 1 (fun i ↦ if i.1 < 2 then 1 else 0) =
      Submodule.span ℂ {(MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ)} := by
    refine le_antisymm (fun F hF ↦ ?_) (Submodule.span_le.mpr ?_)
    · obtain ⟨hF1, hF2⟩ := mem_polyMultiplicitySpace_iff.mp hF
      rw [Submodule.mem_span_singleton]
      refine ⟨MvPolynomial.eval (Pi.single 2 1) F, ?_⟩
      have h0 : MvPolynomial.eval (Pi.single 0 1) F = 0 := by
        have hm0 := hF2 ⟨0, by omega⟩
        change HasProjMultiplicityAtLeast F (q ⟨0, by omega⟩) 1 at hm0
        rwa [hasProjMultiplicityAtLeast_one_iff, hq0, stdThreePoints_def,
          projPolyVanishes_mk_iff_of_isHomogeneous hF1] at hm0
      have h1 : MvPolynomial.eval (Pi.single 1 1) F = 0 := by
        have hm1 := hF2 ⟨1, by omega⟩
        change HasProjMultiplicityAtLeast F (q ⟨1, by omega⟩) 1 at hm1
        rwa [hasProjMultiplicityAtLeast_one_iff, hq1, stdThreePoints_def,
          projPolyVanishes_mk_iff_of_isHomogeneous hF1] at hm1
      conv_rhs => rw [eq_sum_eval_single_smul_X_of_isHomogeneous_one hF1, Fin.sum_univ_three]
      simp [h0, h1]
    · rintro _ rfl
      refine mem_polyMultiplicitySpace_iff.mpr ⟨MvPolynomial.isHomogeneous_X ℂ 2, fun i ↦ ?_⟩
      by_cases hi : i.1 < 2
      · have hval : (if i.1 < 2 then 1 else 0) = 1 := ite_eq_left hi
        rw [hval, hasProjMultiplicityAtLeast_one_iff]
        rcases i with ⟨iv, hiv⟩
        dsimp at hi
        have hiv01 : iv = 0 ∨ iv = 1 := by omega
        rcases hiv01 with rfl | rfl
        · change projPolyVanishes (MvPolynomial.X 2) (q ⟨0, by omega⟩)
          rw [hq0, stdThreePoints_def,
            projPolyVanishes_mk_iff_of_isHomogeneous (MvPolynomial.isHomogeneous_X ℂ 2)]; simp
        · change projPolyVanishes (MvPolynomial.X 2) (q ⟨1, by omega⟩)
          rw [hq1, stdThreePoints_def,
            projPolyVanishes_mk_iff_of_isHomogeneous (MvPolynomial.isHomogeneous_X ℂ 2)]; simp
      · rw [show (if i.1 < 2 then 1 else 0) = 0 from ite_eq_right hi]
        exact hasProjMultiplicityAtLeast_zero_right _ _
  rw [hspan]
  exact finrank_span_singleton (MvPolynomial.X_ne_zero (2 : Fin 3))

private lemma finrank_degree_one_one_point {r : ℕ} (hr1 : 1 ≤ r)
    (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) :
    Module.finrank ℂ
      (polyMultiplicitySpace pts 1 (fun i ↦ if i.1 < 1 then 1 else 0)) = 2 := by
  have hex_p₁ : ∃ p₁ : ℙ ℂ (Fin 3 → ℂ), pts ⟨0, hr1⟩ ≠ p₁ := by
    by_cases h0 : pts ⟨0, hr1⟩ = stdThreePoints 0
    · exact ⟨stdThreePoints 1, fun h1 ↦
        (by decide : (0 : Fin 3) ≠ 1) (injective_stdThreePoints (h0.symm.trans h1))⟩
    · exact ⟨stdThreePoints 0, h0⟩
  obtain ⟨p₁, hp₁⟩ := hex_p₁
  obtain ⟨A, hA0, _⟩ := exists_frame_two_points hp₁
  let q : Fin r → ℙ ℂ (Fin 3 → ℂ) :=
    Projectivization.map A.symm.toLinearMap A.symm.injective ∘ pts
  have hpts_eq : Projectivization.map A.toLinearMap A.injective ∘ q = pts := by
    ext i; simp only [q, Function.comp_apply]
    induction pts i using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
  rw [← hpts_eq, finrank_polyMultiplicitySpace_map_linearEquiv]
  have hq0 : q ⟨0, hr1⟩ = stdThreePoints 0 := by
    simp only [q, Function.comp_apply, ← hA0]
    induction stdThreePoints 0 using Projectivization.ind with
    | h v hv => simp [Projectivization.map_mk]
  let basisVec : Fin 2 → MvPolynomial (Fin 3) ℂ := ![MvPolynomial.X 1, MvPolynomial.X 2]
  have hli : LinearIndependent ℂ basisVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have hev1 := congrArg (MvPolynomial.eval (Pi.single 1 1)) hc
    have hev2 := congrArg (MvPolynomial.eval (Pi.single 2 1)) hc
    simp only [basisVec, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
      MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), mul_one, mul_zero, add_zero,
      zero_add] at hev1 hev2
    intro j; fin_cases j <;> assumption
  have hspan : polyMultiplicitySpace q 1 (fun i ↦ if i.1 < 1 then 1 else 0) =
      Submodule.span ℂ (Set.range basisVec) := by
    refine le_antisymm (fun F hF ↦ ?_) (Submodule.span_le.mpr ?_)
    · obtain ⟨hF1, hF2⟩ := mem_polyMultiplicitySpace_iff.mp hF
      have h0 : MvPolynomial.eval (Pi.single 0 1) F = 0 := by
        have hm0 := hF2 ⟨0, hr1⟩
        change HasProjMultiplicityAtLeast F (q ⟨0, hr1⟩) 1 at hm0
        rwa [hasProjMultiplicityAtLeast_one_iff, hq0, stdThreePoints_def,
          projPolyVanishes_mk_iff_of_isHomogeneous hF1] at hm0
      have hdecomp : F = MvPolynomial.eval (Pi.single 1 1) F • basisVec 0 +
          MvPolynomial.eval (Pi.single 2 1) F • basisVec 1 := by
        conv_lhs => rw [eq_sum_eval_single_smul_X_of_isHomogeneous_one hF1, Fin.sum_univ_three]
        simp [h0, basisVec]
      rw [hdecomp]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rintro _ ⟨j, rfl⟩
      have hmem_X : ∀ k : Fin 3, k = 1 ∨ k = 2 →
          MvPolynomial.X k ∈ polyMultiplicitySpace q 1 (fun i ↦ if i.1 < 1 then 1 else 0) :=
        fun k hk ↦ mem_polyMultiplicitySpace_iff.mpr ⟨MvPolynomial.isHomogeneous_X ℂ k, fun i ↦ by
          by_cases hi : i.1 < 1
          · have hi0 : i = ⟨0, hr1⟩ := Fin.ext (Nat.lt_one_iff.mp hi)
            subst hi0
            change HasProjMultiplicityAtLeast (MvPolynomial.X k) (q ⟨0, hr1⟩) 1
            rw [hasProjMultiplicityAtLeast_one_iff, hq0, stdThreePoints_def,
              projPolyVanishes_mk_iff_of_isHomogeneous (MvPolynomial.isHomogeneous_X ℂ k)]
            rcases hk with rfl | rfl <;> simp
          · rw [show (if i.1 < 1 then 1 else 0) = 0 from ite_eq_right hi]
            exact hasProjMultiplicityAtLeast_zero_right _ _⟩
      fin_cases j
      · exact hmem_X 1 (Or.inl rfl)
      · exact hmem_X 2 (Or.inr rfl)
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

private lemma exists_perm_two {r : ℕ} (hr2 : 2 ≤ r) {i₀ i₁ : Fin r} (h01 : i₀ ≠ i₁) :
    ∃ σ : Equiv.Perm (Fin r), σ ⟨0, by omega⟩ = i₀ ∧ σ ⟨1, by omega⟩ = i₁ := by
  let τ₁ : Equiv.Perm (Fin r) := Equiv.swap ⟨0, by omega⟩ i₀
  have hne : τ₁.symm i₁ ≠ ⟨0, by omega⟩ := fun h ↦
    h01.symm (by simpa [τ₁] using congrArg τ₁ h)
  let τ₂ : Equiv.Perm (Fin r) := Equiv.swap ⟨1, by omega⟩ (τ₁.symm i₁)
  refine ⟨τ₂.trans τ₁, ?_, ?_⟩
  · have h10 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    change τ₁ (τ₂ ⟨0, by omega⟩) = i₀
    rw [Equiv.swap_apply_of_ne_of_ne h10 hne.symm]
    simp [τ₁]
  · simp [τ₁, τ₂]

private lemma exists_perm_three {r : ℕ} (hr3 : 3 ≤ r) {i₀ i₁ i₂ : Fin r}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ∃ σ : Equiv.Perm (Fin r),
      σ ⟨0, by omega⟩ = i₀ ∧ σ ⟨1, by omega⟩ = i₁ ∧ σ ⟨2, by omega⟩ = i₂ := by
  obtain ⟨σ₂, hs0, hs1⟩ := exists_perm_two (by omega) h01
  have hne0 : σ₂.symm i₂ ≠ ⟨0, by omega⟩ := fun h ↦
    h02.symm (by simpa [hs0] using congrArg σ₂ h)
  have hne1 : σ₂.symm i₂ ≠ ⟨1, by omega⟩ := fun h ↦
    h12.symm (by simpa [hs1] using congrArg σ₂ h)
  let τ₃ : Equiv.Perm (Fin r) := Equiv.swap ⟨2, by omega⟩ (σ₂.symm i₂)
  refine ⟨τ₃.trans σ₂, ?_, ?_, ?_⟩
  · have h02' : (⟨0, by omega⟩ : Fin r) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    simp [τ₃, hs0, Equiv.swap_apply_of_ne_of_ne h02' hne0.symm]
  · have h12' : (⟨1, by omega⟩ : Fin r) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    simp [τ₃, hs1, Equiv.swap_apply_of_ne_of_ne h12' hne1.symm]
  · simp [τ₃]

private lemma nonpos_coord_of_isDelPezzoMinusOne_pos {r : ℕ} (hr8 : r ≤ 8)
    {d : ℤ} {a : Fin r → ℤ} (h : IsDelPezzoMinusOne r (d, a)) (hd : 1 ≤ d) (x : Fin r) :
    a x ≤ 0 := by
  have hy_orth : (d, a) - delPezzoExceptional r x ∈
      (delPezzoForm r).orthogonal (ℤ ∙ delPezzoCanonical r) := by
    rw [mem_orthogonal_span_canonical_iff, map_sub, h.2,
      (isDelPezzoMinusOne_exceptional r x).2, sub_self]
  have hy_ne : (d, a) - delPezzoExceptional r x ≠ 0 := fun h0 ↦ by
    have := congrArg Prod.fst (sub_eq_zero.mp h0)
    simp only [delPezzoExceptional_fst] at this; omega
  have hle := delPezzoForm_self_le_neg_two_of_mem_orthogonal hr8 hy_orth hy_ne
  have hpair : delPezzoForm r (d, a) (delPezzoExceptional r x) = -a x := by
    rw [delPezzoForm_apply, delPezzoExceptional_fst, delPezzoExceptional_snd,
      Finset.sum_eq_single x (fun b _ hbx ↦ by simp [hbx])
        (fun hx ↦ (hx (Finset.mem_univ x)).elim)]
    simp
  have hcomm : delPezzoForm r (delPezzoExceptional r x) (d, a) = -a x := by
    rw [delPezzoForm_comm, hpair]
  simp only [map_sub, LinearMap.sub_apply, h.1, (isDelPezzoMinusOne_exceptional r x).1,
    hpair, hcomm] at hle
  omega

private lemma nonpos_coord_of_isDelPezzoConicClass {r : ℕ} (hr8 : r ≤ 8)
    {d : ℤ} {a : Fin r → ℤ} (hC : IsDelPezzoConicClass r (d, a)) (x : Fin r) :
    a x ≤ 0 := by
  obtain ⟨hd1, _⟩ := degree_bounds_of_isDelPezzoConicClass hr8 hC
  let y : ℤ × (Fin r → ℤ) := (d, a) - (2 : ℤ) • delPezzoExceptional r x
  have hy_orth : y ∈ (delPezzoForm r).orthogonal (ℤ ∙ delPezzoCanonical r) := by
    rw [mem_orthogonal_span_canonical_iff]
    simp only [y, map_sub, map_smul, hC.map_canonical,
      (isDelPezzoMinusOne_exceptional r x).2, smul_eq_mul]; omega
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have := congrArg Prod.fst (sub_eq_zero.mp h0)
    simp only [Prod.smul_fst, delPezzoExceptional_fst, smul_eq_mul, mul_zero] at this; omega
  have hle := delPezzoForm_self_le_neg_two_of_mem_orthogonal hr8 hy_orth hy_ne
  have hpair : delPezzoForm r (d, a) (delPezzoExceptional r x) = -a x := by
    rw [delPezzoForm_apply, delPezzoExceptional_fst, delPezzoExceptional_snd,
      Finset.sum_eq_single x (fun b _ hbx ↦ by simp [hbx])
        (fun hx ↦ (hx (Finset.mem_univ x)).elim)]
    simp
  have hcomm : delPezzoForm r (delPezzoExceptional r x) (d, a) = -a x := by
    rw [delPezzoForm_comm, hpair]
  simp only [y, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    (isDelPezzoConicClass_iff.mp hC).1, (isDelPezzoMinusOne_exceptional r x).1,
    hpair, hcomm, smul_eq_mul] at hle
  omega

private lemma exists_three_noether_descent {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {d c : ℤ} {a : Fin r → ℤ} (hd : 2 ≤ d) (hc : c = 1 ∨ c = 2)
    (hs1 : ∑ x : Fin r, a x = c - 3 * d) (hs2 : ∑ x : Fin r, a x ^ 2 = d ^ 2 + (2 - c))
    (hnonpos : ∀ x : Fin r, a x ≤ 0) :
    ∃ i₀ i₁ i₂ : Fin r, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧ d + a i₀ + a i₁ + a i₂ < 0 := by
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ a
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hs1_ne : (Finset.univ.erase i₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega
  obtain ⟨i₁, hi₁_mem, hi₁_min⟩ := Finset.exists_min_image (Finset.univ.erase i₀) a hs1_ne
  have hs2_ne : ((Finset.univ.erase i₀).erase i₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi₁_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega
  obtain ⟨i₂, hi₂_mem, hi₂_min⟩ :=
    Finset.exists_min_image ((Finset.univ.erase i₀).erase i₁) a hs2_ne
  have h01 : i₀ ≠ i₁ := (Finset.mem_erase.mp hi₁_mem).1.symm
  have h12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂_mem).1.symm
  have h02 : i₀ ≠ i₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₂_mem).2).1.symm
  refine ⟨i₀, i₁, i₂, h01, h02, h12, ?_⟩
  by_contra! hge0
  let m : Fin r → ℤ := fun x ↦ -a x
  have hm0 : ∀ x : Fin r, 0 ≤ m x := fun x ↦ by dsimp [m]; have := hnonpos x; omega
  have hm_ord1 : m i₁ ≤ m i₀ := by
    dsimp [m]; linarith [hi₀_min i₁ (Finset.mem_univ i₁)]
  have hm_rest : ∀ x ∈ (Finset.univ.erase i₀).erase i₁, m x ≤ m i₂ := fun x hx ↦ by
    dsimp [m]; linarith [hi₂_min x hx]
  have hm_sum_le : m i₀ + m i₁ + m i₂ ≤ d := by dsimp [m]; omega
  let R := ((Finset.univ.erase i₀).erase i₁).erase i₂
  have hR1 : (∑ x ∈ R, m x) + m i₂ + m i₁ + m i₀ = 3 * d - c := by
    have e3 := Finset.sum_erase_add ((Finset.univ.erase i₀).erase i₁) m hi₂_mem
    have e2 := Finset.sum_erase_add (Finset.univ.erase i₀) m hi₁_mem
    have e1 := Finset.sum_erase_add Finset.univ m (Finset.mem_univ i₀)
    have hm_s1 : ∑ x : Fin r, m x = 3 * d - c := by
      have : ∑ x : Fin r, m x = -∑ x : Fin r, a x := by simp [m, Finset.sum_neg_distrib]
      omega
    dsimp [R]; omega
  have hR2 : (∑ x ∈ R, m x ^ 2) + m i₂ ^ 2 + m i₁ ^ 2 + m i₀ ^ 2 = d ^ 2 + (2 - c) := by
    have e3 := Finset.sum_erase_add ((Finset.univ.erase i₀).erase i₁) (fun x ↦ m x ^ 2) hi₂_mem
    have e2 := Finset.sum_erase_add (Finset.univ.erase i₀) (fun x ↦ m x ^ 2) hi₁_mem
    have e1 := Finset.sum_erase_add Finset.univ (fun x ↦ m x ^ 2) (Finset.mem_univ i₀)
    have hm_s2 : ∑ x : Fin r, m x ^ 2 = d ^ 2 + (2 - c) := by
      rw [show (fun x ↦ m x ^ 2) = fun x ↦ a x ^ 2 by ext x; dsimp [m]; ring, hs2]
    dsimp [R]; omega
  have hR_bound : ∑ x ∈ R, m x ^ 2 ≤ m i₂ * ∑ x ∈ R, m x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx ↦ by
      rw [sq, mul_comm]
      exact mul_le_mul_of_nonneg_right (hm_rest x (Finset.mem_erase.mp hx).2) (hm0 x)
  have hR_card : ∑ x ∈ R, m x ≤ 5 * m i₂ := by
    have h1 : ∑ x ∈ R, m x ≤ ∑ _x ∈ R, m i₂ :=
      Finset.sum_le_sum fun x hx ↦ hm_rest x (Finset.mem_erase.mp hx).2
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard : R.card = r - 3 := by
      dsimp [R]
      rw [Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem hi₁_mem,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega
    have hm2_0 := hm0 i₂
    have hrc : (R.card : ℤ) ≤ 5 := by omega
    nlinarith
  have hm_ord1 : m i₁ ≤ m i₀ := by dsimp [m]; linarith [hi₀_min i₁ (Finset.mem_univ i₁)]
  have hm_ord2 : m i₂ ≤ m i₁ := by
    dsimp [m]; linarith [hi₁_min i₂ (Finset.mem_erase.mp hi₂_mem).2]
  have h3m2 : 3 * m i₂ ≤ d := by omega
  rcases hc with rfl | rfl <;> nlinarith [hm0 i₀, hm0 i₁, hm0 i₂]

/-- Proposition (`\label{prop:cdp-cremona-linear-iso}`(i)): For $r \le 8$, `pts` in del Pezzo
general position, and any $(-1)$-class $\ell \in \mathcal{E}(r)$ with $1 \le \ell_1$, the space
`polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat)` has $\mathbb{C}$-dimension $1$. -/
theorem finrank_polyMultiplicitySpace_of_isDelPezzoMinusOne {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (hgp : IsInDelPezzoGeneralPosition pts)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1) :
    Module.finrank ℂ
      (polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat)) = 1 := by
  suffices hmain : ∀ n : ℕ, ∀ {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)},
      IsInDelPezzoGeneralPosition pts → ∀ {ℓ : ℤ × (Fin r → ℤ)},
      IsDelPezzoMinusOne r ℓ → 1 ≤ ℓ.1 → ℓ.1.toNat = n →
      Module.finrank ℂ
        (polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat)) = 1 from
    hmain ℓ.1.toNat hgp hℓ hd1 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pts hgp ℓ hℓ hd1 hn
    rcases ℓ with ⟨d, a⟩
    dsimp only at hd1 hn ⊢
    rcases eq_or_lt_of_le hd1 with rfl | hd2_lt
    · obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoMinusOne hℓ
      have h01_val : ∀ x : Fin r, a x = 0 ∨ a x = -1 := fun x ↦ by
        have hnonneg : ∀ y : Fin r, 0 ≤ a y * (a y + 1) := fun y ↦ by
          nlinarith [sq_nonneg (2 * a y + 1)]
        have hsum0 : ∑ y : Fin r, a y * (a y + 1) = 0 := by
          rw [show ∑ y : Fin r, a y * (a y + 1) = (∑ y : Fin r, a y ^ 2) + ∑ y : Fin r, a y by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
          omega
        have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnonneg y).mp hsum0 x
          (Finset.mem_univ x)
        rcases mul_eq_zero.mp hx0 with h1 | h2 <;> omega
      let s := Finset.univ.filter fun x : Fin r ↦ a x = -1
      have hs_card : s.card = 2 := by
        have hsum_s : ∑ x : Fin r, a x = -(s.card : ℤ) := by
          rw [show a = fun x ↦ if x ∈ s then (-1 : ℤ) else 0 by
            ext x; rcases h01_val x with h0 | hm1 <;> simp [s, *]]
          simp
        omega
      have hr2 : 2 ≤ r := by
        have := Finset.card_le_univ s
        rw [Fintype.card_fin] at this; omega
      obtain ⟨i₀, i₁, h01, hs_eq⟩ := Finset.card_eq_two.mp hs_card
      obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_two hr2 h01
      rw [← finrank_polyMultiplicitySpace_comp_perm σ]
      have hm_eq : ((fun i : Fin r ↦ (-a i).toNat) ∘ σ) =
          fun i : Fin r ↦ if i.1 < 2 then 1 else 0 := by
        ext i; simp only [Function.comp_apply]
        have hmem_iff : σ i ∈ s ↔ i.1 < 2 := by
          rw [hs_eq, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (h | h)
            · simp [σ.injective (h.trans hσ0.symm)]
            · simp [σ.injective (h.trans hσ1.symm)]
          · intro hlt; rcases i with ⟨iv, hiv⟩; interval_cases iv
            · exact Or.inl hσ0
            · exact Or.inr hσ1
        by_cases hi : i.1 < 2
        · have hs_in : σ i ∈ s := hmem_iff.mpr hi
          have ha_eq : a (σ i) = -1 := (Finset.mem_filter.mp hs_in).2
          simp [hi, ha_eq]
        · have hs_out : σ i ∉ s := fun h ↦ hi (hmem_iff.mp h)
          have ha_eq : a (σ i) = 0 := (h01_val (σ i)).resolve_right fun hm1 ↦
            hs_out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩)
          simp [hi, ha_eq]
      rw [show (1 : ℤ).toNat = 1 by rfl, hm_eq]
      exact finrank_degree_one_two_points hr2 fun heq ↦
        h01 (by rw [← hσ0, ← hσ1]; exact hgp.injective heq)
    · have hd2 : 2 ≤ d := by omega
      obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoMinusOne hℓ
      have hr3 : 3 ≤ r := by
        by_contra! hr2
        have hcs := sq_sum_le_card_mul_sum_sq a
        have hnn : 0 ≤ ∑ x : Fin r, a x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg (a x)
        have hmul : (r : ℤ) * ∑ x : Fin r, a x ^ 2 ≤ 2 * ∑ x : Fin r, a x ^ 2 :=
          mul_le_mul_of_nonneg_right (by omega) hnn
        rw [hs1] at hcs; rw [hs2] at hmul; nlinarith
      have hnonpos : ∀ x : Fin r, a x ≤ 0 := nonpos_coord_of_isDelPezzoMinusOne_pos hr8 hℓ hd1
      obtain ⟨i₀, i₁, i₂, h01, h02, h12, hdesc⟩ :=
        exists_three_noether_descent hr3 hr8 hd2 (Or.inl rfl) hs1 (by simpa using hs2) hnonpos
      obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_three hr3 h01 h02 h12
      let a₁ : Fin r → ℤ := a ∘ σ
      have hℓ₁ : IsDelPezzoMinusOne r (d, a₁) := by
        have hperm : delPezzoPermEquiv r σ.symm (d, a) = (d, a₁) := by
          ext; · simp
          · rename_i x; simp [a₁]
        rw [← hperm]
        exact (isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff
          (delPezzoPermEquiv_mem_delPezzoWeylGroup r σ.symm) (d, a)).mpr hℓ
      have hgp₁ : IsInDelPezzoGeneralPosition (pts ∘ σ) :=
        (isInDelPezzoGeneralPosition_comp_perm_iff σ).mpr hgp
      let v' := delPezzoCremonaEquiv r hr3 (d, a₁)
      have hv' : IsDelPezzoMinusOne r v' :=
        (isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff
          (delPezzoCremonaEquiv_mem_delPezzoWeylGroup r hr3) (d, a₁)).mpr hℓ₁
      have hform₁ : delPezzoForm r (d, a₁)
          (cremonaRoot r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) =
          d + a i₀ + a i₁ + a i₂ := by
        have hroot_lin : cremonaRoot r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ =
            delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
              delPezzoExceptional r ⟨1, by omega⟩ - delPezzoExceptional r ⟨2, by omega⟩ := by
          ext; · simp
          · rename_i x; simp [cremonaRoot_snd, sub_eq_add_neg, add_assoc]
        have hE : ∀ x : Fin r, delPezzoForm r (d, a₁) (delPezzoExceptional r x) = -a₁ x :=
          fun x ↦ by
            rw [delPezzoForm_apply, delPezzoExceptional_fst, delPezzoExceptional_snd,
              Finset.sum_eq_single x (fun b _ hbx ↦ by simp [hbx])
                (fun hx ↦ (hx (Finset.mem_univ x)).elim)]
            simp
        rw [hroot_lin, map_sub, map_sub, map_sub, hE, hE, hE]
        simp only [delPezzoForm_apply, delPezzoHyperplane_fst, delPezzoHyperplane_snd,
          Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, mul_one, a₁,
          Function.comp_apply,
          hσ0, hσ1, hσ2]
        ring
      have hd'_val : v'.1 = d + (d + a i₀ + a i₁ + a i₂) := by
        simp only [v', delPezzoCremonaEquiv_apply, cremonaReflection_apply, Prod.fst_add,
          Prod.smul_fst, cremonaRoot_fst, smul_eq_mul, mul_one]
        rw [hform₁]
      have hd'_lt : v'.1 < d := by omega
      have hd'_ge0 : 0 ≤ v'.1 := (degree_bounds_of_isDelPezzoMinusOne hr8 hv').1
      have hd'_ge1 : 1 ≤ v'.1 := by
        by_contra! hd'0
        have hd'_zero : v'.1 = 0 := by omega
        have hsv'2 : ∑ x : Fin r, v'.2 x ^ 2 = v'.1 ^ 2 + 1 := by
          simpa [v'] using (sum_and_sum_sq_of_isDelPezzoMinusOne hv').2
        have hinv_v : delPezzoCremonaEquiv r hr3 v' = (d, a₁) :=
          cremonaReflection_involutive
            (show (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff])
            (show (⟨0, by omega⟩ : Fin r) ≠ ⟨2, by omega⟩ by simp [Fin.ext_iff])
            (show (⟨1, by omega⟩ : Fin r) ≠ ⟨2, by omega⟩ by simp [Fin.ext_iff]) _
        have hform_rev : delPezzoForm r v'
            (cremonaRoot r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) =
            v'.2 ⟨0, by omega⟩ + v'.2 ⟨1, by omega⟩ + v'.2 ⟨2, by omega⟩ := by
          have hroot_lin : cremonaRoot r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ =
              delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
                delPezzoExceptional r ⟨1, by omega⟩ - delPezzoExceptional r ⟨2, by omega⟩ := by
            ext; · simp
            · rename_i x; simp [cremonaRoot_snd, sub_eq_add_neg, add_assoc]
          have hE : ∀ x : Fin r, delPezzoForm r v' (delPezzoExceptional r x) = -v'.2 x :=
            fun x ↦ by
              rw [delPezzoForm_apply, delPezzoExceptional_fst, delPezzoExceptional_snd,
                Finset.sum_eq_single x (fun b _ hbx ↦ by simp [hbx])
                  (fun hx ↦ (hx (Finset.mem_univ x)).elim)]
              simp
          rw [hroot_lin, map_sub, map_sub, map_sub, hE, hE, hE]
          simp [delPezzoForm_apply, hd'_zero]
        have hd_eq : d = v'.2 ⟨0, by omega⟩ + v'.2 ⟨1, by omega⟩ + v'.2 ⟨2, by omega⟩ := by
          have h1 := congrArg Prod.fst hinv_v
          simp only [delPezzoCremonaEquiv_apply, cremonaReflection_apply, Prod.fst_add,
            Prod.smul_fst, cremonaRoot_fst, smul_eq_mul, mul_one, hd'_zero, zero_add] at h1
          rw [hform_rev] at h1
          exact h1.symm
        let t3 : Finset (Fin r) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
        have hsub_sq : ∑ x ∈ t3, v'.2 x ^ 2 ≤ ∑ x : Fin r, v'.2 x ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t3) fun x _ _ ↦ sq_nonneg _
        have ht3_sq : ∑ x ∈ t3, v'.2 x ^ 2 =
            v'.2 ⟨0, by omega⟩ ^ 2 + v'.2 ⟨1, by omega⟩ ^ 2 + v'.2 ⟨2, by omega⟩ ^ 2 := by
          simp [t3, Fin.ext_iff, add_assoc]
        rw [ht3_sq, hsv'2] at hsub_sq
        nlinarith [sq_nonneg (v'.2 ⟨0, by omega⟩ - v'.2 ⟨1, by omega⟩),
          sq_nonneg (v'.2 ⟨0, by omega⟩ - v'.2 ⟨2, by omega⟩),
          sq_nonneg (v'.2 ⟨1, by omega⟩ - v'.2 ⟨2, by omega⟩)]
      have hnonpos' : ∀ x : Fin r, v'.2 x ≤ 0 :=
        nonpos_coord_of_isDelPezzoMinusOne_pos hr8 hv' hd'_ge1
      let A := cremonaFrameEquiv hr3 hgp₁
      have hA := cremonaFrameEquiv_spec hr3 hgp₁
      have hrefl_nat :
          delPezzoCremonaEquiv r hr3
              ((d.toNat : ℤ), fun i ↦ -(((fun j ↦ (-a₁ j).toNat) i : ℕ) : ℤ)) =
            ((v'.1.toNat : ℤ), fun i ↦ -(((-v'.2 i).toNat : ℕ) : ℤ)) := by
        have hl : ((d.toNat : ℤ), fun i ↦ -(((fun j ↦ (-a₁ j).toNat) i : ℕ) : ℤ)) = (d, a₁) := by
          ext; · exact Int.toNat_of_nonneg (by omega)
          · rename_i i
            change -((((-a (σ i)).toNat : ℕ) : ℤ)) = a (σ i)
            rw [Int.toNat_of_nonneg (neg_nonneg.mpr (hnonpos (σ i)))]; ring
        have hr_eq : ((v'.1.toNat : ℤ), fun i ↦ -(((-v'.2 i).toNat : ℕ) : ℤ)) = v' := by
          ext
          · change (v'.1.toNat : ℤ) = v'.1
            exact Int.toNat_of_nonneg (by omega)
          · rename_i i
            change -(((-v'.2 i).toNat : ℕ) : ℤ) = v'.2 i
            rw [Int.toNat_of_nonneg (neg_nonneg.mpr (hnonpos' i))]; ring
        rw [hl, hr_eq]
      rw [← finrank_polyMultiplicitySpace_comp_perm σ,
        show (fun i ↦ (-a i).toNat) ∘ σ = fun i ↦ (-a₁ i).toNat from rfl,
        finrank_polyMultiplicitySpace_cremonaConfig hr3 hgp₁ A hA hrefl_nat]
      exact ih v'.1.toNat (by omega) (hgp₁.cremonaConfig hr3 hr8 A hA) hv' hd'_ge1 rfl

/-- Finset version of `finrank_polyMultiplicitySpace_of_isDelPezzoMinusOne` for
`ℓ ∈ delPezzoMinusOneFinset r` ($r \le 8$, $1 \le \ell_1$). -/
theorem finrank_polyMultiplicitySpace_minusOne_eq_one {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (hgp : IsInDelPezzoGeneralPosition pts)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : ℓ ∈ delPezzoMinusOneFinset r) (hd1 : 1 ≤ ℓ.1) :
    Module.finrank ℂ
      (polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat)) = 1 :=
  finrank_polyMultiplicitySpace_of_isDelPezzoMinusOne hr8 hgp
    ((mem_delPezzoMinusOneFinset_iff hr8).mp hℓ) hd1

/-- Proposition (`\label{prop:cdp-cremona-linear-iso}`(ii)): For $r \le 8$, `pts` in del Pezzo
general position, and any conic bundle class $C \in \mathcal{C}(r)$, the space
`polyMultiplicitySpace pts C.1.toNat (fun i ↦ (-C.2 i).toNat)` has $\mathbb{C}$-dimension $2$. -/
theorem finrank_polyMultiplicitySpace_of_isDelPezzoConicClass {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (hgp : IsInDelPezzoGeneralPosition pts)
    {C : ℤ × (Fin r → ℤ)} (hC : IsDelPezzoConicClass r C) :
    Module.finrank ℂ
      (polyMultiplicitySpace pts C.1.toNat (fun i ↦ (-C.2 i).toNat)) = 2 := by
  suffices hmain : ∀ n : ℕ, ∀ {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)},
      IsInDelPezzoGeneralPosition pts → ∀ {C : ℤ × (Fin r → ℤ)},
      IsDelPezzoConicClass r C → C.1.toNat = n →
      Module.finrank ℂ
        (polyMultiplicitySpace pts C.1.toNat (fun i ↦ (-C.2 i).toNat)) = 2 from
    hmain C.1.toNat hgp hC rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pts hgp C hC hn
    rcases C with ⟨d, a⟩
    dsimp only at hn ⊢
    obtain ⟨hd1, _⟩ := degree_bounds_of_isDelPezzoConicClass hr8 hC
    rcases eq_or_lt_of_le hd1 with rfl | hd2_lt
    · obtain ⟨i₀, hi₀⟩ := eq_hyperplane_sub_exceptional_of_isDelPezzoConicClass hC rfl
      have hr1 : 1 ≤ r := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
      let σ : Equiv.Perm (Fin r) := Equiv.swap ⟨0, hr1⟩ i₀
      rw [← finrank_polyMultiplicitySpace_comp_perm σ]
      have hm_eq : ((fun i : Fin r ↦ (-a i).toNat) ∘ σ) =
          fun i : Fin r ↦ if i.1 < 1 then 1 else 0 := by
        ext i; simp only [Function.comp_apply]
        have hai : ∀ x : Fin r, a x = if x = i₀ then -1 else 0 := fun x ↦ by
          have hx := congr_fun (congrArg Prod.snd hi₀) x
          simp only [Prod.snd_sub, delPezzoHyperplane_snd, delPezzoExceptional_snd, Pi.sub_apply,
            Pi.zero_apply, zero_sub, Pi.single_apply] at hx
          split_ifs at hx ⊢ <;> omega
        rw [hai (σ i)]
        by_cases hi : i.1 < 1
        · have hi0 : i = ⟨0, hr1⟩ := Fin.ext (Nat.lt_one_iff.mp hi)
          subst hi0; simp [σ]
        · have hne : σ i ≠ i₀ := fun h ↦ by
            have := σ.injective (h.trans (Equiv.swap_apply_left ⟨0, hr1⟩ i₀).symm)
            rw [this] at hi; simp at hi
          simp [hi, hne]
      rw [show (1 : ℤ).toNat = 1 by rfl, hm_eq]
      exact finrank_degree_one_one_point hr1 (pts ∘ σ)
    · have hd2 : 2 ≤ d := by omega
      obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoConicClass hC
      have hr3 : 3 ≤ r := by
        by_contra! hr2
        have hcs := sq_sum_le_card_mul_sum_sq a
        have hnn : 0 ≤ ∑ x : Fin r, a x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg (a x)
        have hmul : (r : ℤ) * ∑ x : Fin r, a x ^ 2 ≤ 2 * ∑ x : Fin r, a x ^ 2 :=
          mul_le_mul_of_nonneg_right (by omega) hnn
        rw [hs1] at hcs; rw [hs2] at hmul; nlinarith
      have hnonpos : ∀ x : Fin r, a x ≤ 0 := nonpos_coord_of_isDelPezzoConicClass hr8 hC
      obtain ⟨i₀, i₁, i₂, h01, h02, h12, hdesc⟩ :=
        exists_three_noether_descent hr3 hr8 hd2 (Or.inr rfl) hs1 (by simpa using hs2) hnonpos
      obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_three hr3 h01 h02 h12
      let a₁ : Fin r → ℤ := a ∘ σ
      have hC₁ : IsDelPezzoConicClass r (d, a₁) := by
        have hperm : delPezzoPermEquiv r σ.symm (d, a) = (d, a₁) := by
          ext; · simp
          · rename_i x; simp [a₁]
        rw [← hperm]
        exact (isDelPezzoConicClass_of_mem_delPezzoWeylGroup_iff
          (delPezzoPermEquiv_mem_delPezzoWeylGroup r σ.symm) (d, a)).mpr hC
      have hgp₁ : IsInDelPezzoGeneralPosition (pts ∘ σ) :=
        (isInDelPezzoGeneralPosition_comp_perm_iff σ).mpr hgp
      let C' := delPezzoCremonaEquiv r hr3 (d, a₁)
      have hC' : IsDelPezzoConicClass r C' :=
        (isDelPezzoConicClass_of_mem_delPezzoWeylGroup_iff
          (delPezzoCremonaEquiv_mem_delPezzoWeylGroup r hr3) (d, a₁)).mpr hC₁
      have hform₁ : delPezzoForm r (d, a₁)
          (cremonaRoot r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) =
          d + a i₀ + a i₁ + a i₂ := by
        have hroot_lin : cremonaRoot r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ =
            delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
              delPezzoExceptional r ⟨1, by omega⟩ - delPezzoExceptional r ⟨2, by omega⟩ := by
          ext; · simp
          · rename_i x; simp [cremonaRoot_snd, sub_eq_add_neg, add_assoc]
        have hE : ∀ x : Fin r, delPezzoForm r (d, a₁) (delPezzoExceptional r x) = -a₁ x :=
          fun x ↦ by
            rw [delPezzoForm_apply, delPezzoExceptional_fst, delPezzoExceptional_snd,
              Finset.sum_eq_single x (fun b _ hbx ↦ by simp [hbx])
                (fun hx ↦ (hx (Finset.mem_univ x)).elim)]
            simp
        rw [hroot_lin, map_sub, map_sub, map_sub, hE, hE, hE]
        simp only [delPezzoForm_apply, delPezzoHyperplane_fst, delPezzoHyperplane_snd,
          Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, mul_one, a₁,
          Function.comp_apply,
          hσ0, hσ1, hσ2]
        ring
      have hd'_val : C'.1 = d + (d + a i₀ + a i₁ + a i₂) := by
        simp only [C', delPezzoCremonaEquiv_apply, cremonaReflection_apply, Prod.fst_add,
          Prod.smul_fst, cremonaRoot_fst, smul_eq_mul, mul_one]
        rw [hform₁]
      have hd'_lt : C'.1 < d := by omega
      have hd'_ge1 : 1 ≤ C'.1 := (degree_bounds_of_isDelPezzoConicClass hr8 hC').1
      have hnonpos' : ∀ x : Fin r, C'.2 x ≤ 0 := nonpos_coord_of_isDelPezzoConicClass hr8 hC'
      let A := cremonaFrameEquiv hr3 hgp₁
      have hA := cremonaFrameEquiv_spec hr3 hgp₁
      have hrefl_nat :
          delPezzoCremonaEquiv r hr3
              ((d.toNat : ℤ), fun i ↦ -(((fun j ↦ (-a₁ j).toNat) i : ℕ) : ℤ)) =
            ((C'.1.toNat : ℤ), fun i ↦ -(((-C'.2 i).toNat : ℕ) : ℤ)) := by
        have hl : ((d.toNat : ℤ), fun i ↦ -(((fun j ↦ (-a₁ j).toNat) i : ℕ) : ℤ)) = (d, a₁) := by
          ext; · exact Int.toNat_of_nonneg (by omega)
          · rename_i i
            change -((((-a (σ i)).toNat : ℕ) : ℤ)) = a (σ i)
            rw [Int.toNat_of_nonneg (neg_nonneg.mpr (hnonpos (σ i)))]; ring
        have hr_eq : ((C'.1.toNat : ℤ), fun i ↦ -(((-C'.2 i).toNat : ℕ) : ℤ)) = C' := by
          ext
          · change (C'.1.toNat : ℤ) = C'.1
            exact Int.toNat_of_nonneg (by omega)
          · rename_i i
            change -(((-C'.2 i).toNat : ℕ) : ℤ) = C'.2 i
            rw [Int.toNat_of_nonneg (neg_nonneg.mpr (hnonpos' i))]; ring
        rw [hl, hr_eq]
      rw [← finrank_polyMultiplicitySpace_comp_perm σ,
        show (fun i ↦ (-a i).toNat) ∘ σ = fun i ↦ (-a₁ i).toNat from rfl,
        finrank_polyMultiplicitySpace_cremonaConfig hr3 hgp₁ A hA hrefl_nat]
      exact ih C'.1.toNat (by omega) (hgp₁.cremonaConfig hr3 hr8 A hA) hC' rfl

/-- Finset version of `finrank_polyMultiplicitySpace_of_isDelPezzoConicClass` for
`C ∈ delPezzoConicFinset r` ($r \le 8$). -/
theorem finrank_polyMultiplicitySpace_conic_eq_two {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (hgp : IsInDelPezzoGeneralPosition pts)
    {C : ℤ × (Fin r → ℤ)} (hC : C ∈ delPezzoConicFinset r) :
    Module.finrank ℂ
      (polyMultiplicitySpace pts C.1.toNat (fun i ↦ (-C.2 i).toNat)) = 2 :=
  finrank_polyMultiplicitySpace_of_isDelPezzoConicClass hr8 hgp
    ((mem_delPezzoConicFinset_iff hr8).mp hC)

end GeneralPositionAndFinrank

section NonVacuityWitnesses

/-- Concrete intended-domain non-vacuity check on `explicitGeneralPositionEight` ($r = 8$):
(1) `stdCremonaPoints explicitGeneralPositionEight` lies in del Pezzo general position and moves
point $4 = [1 : 2 : 3]$ to a genuinely distinct point $[6 : 3 : 2] \ne [1 : 2 : 3]$;
(2) `polyMultiplicitySpace` has $\mathbb{C}$-dimension $1$ on $H_8 - E_0 - E_1$ and on the
five-point conic class $2 H_8 - \sum_{i < 5} E_i$;
(3) `polyMultiplicitySpace` has $\mathbb{C}$-dimension $2$ on the conic pencil class $H_8 - E_0$. -/
theorem explicitGeneralPositionEight_cremona_nonvacuity :
    IsInDelPezzoGeneralPosition (stdCremonaPoints explicitGeneralPositionEight) ∧
      stdCremonaPoints explicitGeneralPositionEight 4 ≠ explicitGeneralPositionEight 4 ∧
      Module.finrank ℂ
        (polyMultiplicitySpace explicitGeneralPositionEight 1
          (fun i : Fin 8 ↦ if i.1 < 2 then 1 else 0)) = 1 ∧
      Module.finrank ℂ
        (polyMultiplicitySpace explicitGeneralPositionEight 2
          (fun i : Fin 8 ↦ if i.1 < 5 then 1 else 0)) = 1 ∧
      Module.finrank ℂ
        (polyMultiplicitySpace explicitGeneralPositionEight 1
          (fun i : Fin 8 ↦ if i = 0 then 1 else 0)) = 2 := by
  have hstd8 : ∀ k : Fin 3, explicitGeneralPositionEight ⟨k.1, by omega⟩ = stdThreePoints k := by
    intro k
    rw [explicitGeneralPositionEight_def, stdThreePoints_def, Projectivization.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    rw [one_smul]
    fin_cases k <;> (ext j; fin_cases j <;> simp [explicitGeneralPositionVec_def])
  have hgp_cr := isInDelPezzoGeneralPosition_stdCremonaPoints (by decide) (by decide)
    isInDelPezzoGeneralPosition_explicitGeneralPositionEight hstd8
  have hne4 : stdCremonaPoints explicitGeneralPositionEight 4 ≠ explicitGeneralPositionEight 4 := by
    rw [stdCremonaPoints_of_ge _ (by decide), explicitGeneralPositionEight_def]
    have hw4 : (![explicitGeneralPositionVec 4 1 * explicitGeneralPositionVec 4 2,
        explicitGeneralPositionVec 4 0 * explicitGeneralPositionVec 4 2,
        explicitGeneralPositionVec 4 0 * explicitGeneralPositionVec 4 1] : Fin 3 → ℂ) ≠ 0 := by
      intro h; have h0 := congrFun h 0; simp [explicitGeneralPositionVec_def] at h0
    rw [cremonaPoint_mk_of_ne_zero _ hw4]
    intro heq
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ hw4 _).mp heq
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [explicitGeneralPositionVec_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Units.smul_def, Pi.smul_apply, smul_eq_mul] at h0 h1
    norm_num at h0 h1
    have hu6 : (u : ℂ) = 6 := by linear_combination h0
    rw [hu6] at h1; norm_num at h1
  let ℓ₁ : ℤ × (Fin 8 → ℤ) := (1, fun i ↦ if i.1 < 2 then -1 else 0)
  have hℓ₁ : IsDelPezzoMinusOne 8 ℓ₁ := by
    rw [isDelPezzoMinusOne_iff]
    decide
  let ℓ₂ : ℤ × (Fin 8 → ℤ) := (2, fun i ↦ if i.1 < 5 then -1 else 0)
  have hℓ₂ : IsDelPezzoMinusOne 8 ℓ₂ := by
    rw [isDelPezzoMinusOne_iff]
    decide
  let C₀ : ℤ × (Fin 8 → ℤ) := delPezzoHyperplane 8 - delPezzoExceptional 8 0
  have hC₀ : IsDelPezzoConicClass 8 C₀ := isDelPezzoConicClass_hyperplane_sub_exceptional 8 0
  have hf1 := finrank_polyMultiplicitySpace_of_isDelPezzoMinusOne (by decide)
    isInDelPezzoGeneralPosition_explicitGeneralPositionEight hℓ₁ (by decide)
  have hf2 := finrank_polyMultiplicitySpace_of_isDelPezzoMinusOne (by decide)
    isInDelPezzoGeneralPosition_explicitGeneralPositionEight hℓ₂ (by decide)
  have hfc := finrank_polyMultiplicitySpace_of_isDelPezzoConicClass (by decide)
    isInDelPezzoGeneralPosition_explicitGeneralPositionEight hC₀
  have hm1 : (fun i : Fin 8 ↦ (-ℓ₁.2 i).toNat) = fun i ↦ if i.1 < 2 then 1 else 0 := by
    ext i; dsimp [ℓ₁]; split_ifs <;> rfl
  have hm2 : (fun i : Fin 8 ↦ (-ℓ₂.2 i).toNat) = fun i ↦ if i.1 < 5 then 1 else 0 := by
    ext i; dsimp [ℓ₂]; split_ifs <;> rfl
  have hmc : (fun i : Fin 8 ↦ (-C₀.2 i).toNat) = fun i ↦ if i = 0 then 1 else 0 := by
    ext i; simp [C₀, Pi.single_apply]; split_ifs <;> rfl
  rw [show ℓ₁.1.toNat = 1 by decide, hm1] at hf1
  rw [show ℓ₂.1.toNat = 2 by decide, hm2] at hf2
  rw [show C₀.1.toNat = 1 by decide, hmc] at hfc
  exact ⟨hgp_cr, hne4, hf1, hf2, hfc⟩

end NonVacuityWitnesses

end AlgebraicGeometry

