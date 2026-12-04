module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveModel
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.BombieriWeilCurve
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.SingularGenusDefect
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Aubry--Perret Bound for Singular Plane Curves

Proves the projective Aubry--Perret singular plane curve point-count theorem
(Aubry--Perret, 1996, Corollary 2.5) under standard Lean axioms:

1. For every finite field $F$ of cardinality $q = |F|$ and every geometrically irreducible
   bivariate polynomial $f \in F[X_0, X_1]$ of total degree $d = \deg(f)$, the projective closure
   zero count $N_{\mathbb{P}, F}(f) = |\mathrm{projZeroFinset}(f)|$ satisfies
   $$|N_{\mathbb{P}, F}(f) - (q + 1)| \le (d - 1)(d - 2)\sqrt{q}$$
   (`MvPolynomial.card_projZeroFinset_sub_card_le_aubryPerret`).
2. For every nonzero linear homogeneous ternary polynomial $G \in F[X_0, X_1, X_2]$, its
   projective zero set in $\mathbb{P}_F(F^3)$ has exact cardinality $q + 1$
   (`MvPolynomial.natCard_projectiveZeroSet_of_isHomogeneous_one`).
3. For every $d \in \mathbb{N}$ and every geometrically irreducible homogeneous ternary polynomial
   $G \in F[X_0, X_1, X_2]$ of degree $d$, its projective zero set
   $V_{\mathbb{P}}(G)(F) \subseteq \mathbb{P}_F(F^3)$ satisfies
   $$||V_{\mathbb{P}}(G)(F)| - (q + 1)| \le (d - 1)(d - 2)\sqrt{q}$$
   (`MvPolynomial.abs_natCard_projectiveZeroSet_sub_card_le_aubryPerret`).

## Main declarations

* `MvPolynomial.card_projZeroFinset_sub_card_le_aubryPerret`: projective closure Aubry--Perret
  bound for geometrically irreducible bivariate polynomials.
* `MvPolynomial.natCard_projectiveZeroSet_of_isHomogeneous_one`: exact projective point count
  $q + 1$ for nonzero linear homogeneous ternary polynomials.
* `MvPolynomial.abs_natCard_projectiveZeroSet_sub_card_le_aubryPerret`: projective Aubry--Perret
  bound for geometrically irreducible homogeneous ternary polynomials.
-/

public section

open scoped IntermediateField Polynomial

namespace MvPolynomial

universe u

/-! ### 1. Projective Closure Aubry--Perret Bound -/

section ProjectiveClosureBound

private lemma card_projZeroFinset_filter_inf_of_totalDegree_eq_one
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : MvPolynomial (Fin 2) F} (hd1 : f.totalDegree = 1) :
    ((projZeroFinset f).filter fun a ↦ a 2 = 0).card = 1 := by
  set c : F := f.coeff 0
  set c₀ : F := f.coeff (Finsupp.single 0 1)
  set c₁ : F := f.coeff (Finsupp.single 1 1)
  have hf_eq : f = C c + (C c₀ * X 0 + C c₁ * X 1) := by
    have h := eq_C_add_sum_C_mul_X_of_totalDegree_le_one hd1.le
    rw [Fin.sum_univ_two] at h
    simpa [c, c₀, c₁, add_assoc] using h
  have hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_coeff_single_one_ne_zero_of_totalDegree_eq_one hd1
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hhom_eval : ∀ a : Fin 3 → F, homEval f a = c * a 2 + c₀ * a 0 + c₁ * a 1 := by
    intro a
    have hhom_def : homEval f a = homEvalDeg f.totalDegree f a := rfl
    have hC0 : (C c : MvPolynomial (Fin 2) F) = monomial 0 c := rfl
    have hX0 : C c₀ * X (0 : Fin 2) = monomial (Finsupp.single 0 1) c₀ := by
      rw [X, C_mul_monomial, mul_one]
    have hX1 : C c₁ * X (1 : Fin 2) = monomial (Finsupp.single 1 1) c₁ := by
      rw [X, C_mul_monomial, mul_one]
    rw [hhom_def, hd1, hf_eq, homEvalDeg_add, homEvalDeg_add, hC0, hX0, hX1,
      homEvalDeg_monomial, homEvalDeg_monomial, homEvalDeg_monomial]
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one, one_mul, add_zero, tsub_zero,
      pow_one, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_add, tsub_self]
    ring
  let aInf : Fin 3 → F := if c₀ = 0 then ![1, 0, 0] else ![-c₁ / c₀, 1, 0]
  refine Finset.card_eq_one.mpr ⟨aInf, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · rw [Finset.mem_filter, mem_projZeroFinset, hhom_eval]
    by_cases hc₀ : c₀ = 0
    · refine ⟨⟨Or.inr (Or.inr ⟨by simp [aInf, hc₀], by simp [aInf, hc₀],
        by simp [aInf, hc₀]⟩), ?_⟩, by simp [aInf, hc₀]⟩
      simp [aInf, hc₀]
    · refine ⟨⟨Or.inr (Or.inl ⟨by simp [aInf, hc₀], by simp [aInf, hc₀]⟩), ?_⟩,
        by simp [aInf, hc₀]⟩
      simp [aInf, hc₀, mul_div_cancel₀ _ hc₀]
  · intro a ha
    simp only [Finset.mem_filter, mem_projZeroFinset, hhom_eval] at ha
    rcases ha with ⟨⟨hnorm, heval⟩, ha2⟩
    rw [ha2, mul_zero, zero_add] at heval
    rcases hnorm with h2 | ⟨_, ha1⟩ | ⟨_, ha1, ha0⟩
    · exact absurd (h2.symm.trans ha2) one_ne_zero
    · rw [ha1, mul_one] at heval
      by_cases hc₀ : c₀ = 0
      · rw [hc₀, zero_mul, zero_add] at heval
        exact absurd heval (hc_ne.resolve_left (not_not.mpr hc₀))
      · have ha0 : a 0 = -c₁ / c₀ := eq_div_of_mul_eq hc₀ (by linear_combination heval)
        ext i; fin_cases i <;> simp [aInf, hc₀, ha0, ha1, ha2]
    · rw [ha0, ha1, mul_one, mul_zero, add_zero] at heval
      ext i; fin_cases i <;> simp [aInf, heval, ha0, ha1, ha2]

/-- **Projective Closure Aubry--Perret Singular Plane Curve Bound**: for every finite field
$F$ of cardinality $q = |F|$ and every geometrically irreducible bivariate polynomial
$f \in F[X_0, X_1]$ of total degree $d = \deg(f)$, the projective closure zero count
$N_{\mathbb{P}, F}(f)$ satisfies
$$|N_{\mathbb{P}, F}(f) - (q + 1)| \le (d - 1)(d - 2)\sqrt{q}.$$ -/
theorem card_projZeroFinset_sub_card_le_aubryPerret
    {F : Type u} [Field F] [Fintype F] {f : MvPolynomial (Fin 2) F}
    (hf : f.IsAbsolutelyIrreducible) :
    |((projZeroFinset f).card : ℝ) - ((Fintype.card F : ℝ) + 1)| ≤
      ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt (Fintype.card F) := by
  classical
  have hd_pos : 1 ≤ f.totalDegree := hf.totalDegree_pos
  rcases eq_or_lt_of_le hd_pos with hd1 | hd_gt1
  · have hcard_aff := affineHypersurfaceCard_of_totalDegree_eq_one hd1.symm
    rw [Fintype.card_fin] at hcard_aff
    have hcard_inf := card_projZeroFinset_filter_inf_of_totalDegree_eq_one hd1.symm
    have hcard_proj := card_projZeroFinset_eq_add f
    rw [hcard_aff, hcard_inf, pow_one] at hcard_proj
    simp [hcard_proj, ← hd1]
  · have hd2 : 2 ≤ f.totalDegree := hd_gt1
    set d := f.totalDegree
    set q : ℕ := Fintype.card F
    have : (Ideal.span ({f} : Set (MvPolynomial (Fin 2) F))).IsPrime :=
      (Ideal.span_singleton_prime hf.ne_zero).mpr hf.irreducible.prime
    set K := FractionRing (MvPolynomial (Fin 2) F ⧸
      Ideal.span ({f} : Set (MvPolynomial (Fin 2) F)))
    let π : MvPolynomial (Fin 2) F →ₐ[F] K :=
      (IsScalarTower.toAlgHom F (MvPolynomial (Fin 2) F ⧸ Ideal.span {f}) K).comp
        (Ideal.Quotient.mkₐ F (Ideal.span {f}))
    let x : K := π (X 0)
    let y : K := π (X 1)
    obtain ⟨_, hker, hgen, hx_tr, hy_tr, hK, hex⟩ := curveFunctionField_data hf hd2
    have hfxy : aeval ![x, y] f = 0 := by
      rw [← RingHom.mem_ker, hker]
      exact Ideal.subset_span rfl
    set C := projZeroFinset f
    let Pset : (Fin 3 → F) → Finset (TauCeti.Place F K) := fun a ↦
      (finite_setOf_isPlaceCenterAt hK hx_tr hy_tr a).toFinset
    have hPset_mem : ∀ a P, P ∈ Pset a ↔ IsPlaceCenterAt x y P a := fun a P ↦ by
      simp only [Pset, Set.Finite.mem_toFinset]
      rfl
    have hPset_center : ∀ a ∈ C, ∀ P ∈ Pset a, IsPlaceCenterAt x y P a :=
      fun a _ P hP ↦ (hPset_mem a P).mp hP
    have hPset_nonempty : ∀ a ∈ C, (Pset a).Nonempty := by
      intro a ha
      simp only [C, mem_projZeroFinset] at ha
      obtain ⟨P, hP⟩ := exists_place_isPlaceCenterAt hK hf.ne_zero hx_tr hy_tr hker ha.1 ha.2
      exact ⟨P, (hPset_mem a P).mpr hP⟩
    let Rset : (Fin 3 → F) → Finset (TauCeti.Place F K) := fun a ↦
      (Pset a).filter fun P ↦ P.degree = 1
    have hRset_disj : Set.PairwiseDisjoint (C : Set (Fin 3 → F)) Rset := by
      intro a ha b hb hab
      change Disjoint (Rset a) (Rset b)
      rw [Finset.disjoint_left]
      intro P hPa hPb
      simp only [Rset, Finset.mem_filter] at hPa hPb
      exact hab ((hPset_center a ha P hPa.1).unique (hPset_center b hb P hPb.1))
    have hrat_eq : TauCeti.rationalPlaceCard hK = ∑ a ∈ C, (Rset a).card := by
      have hset : {P : TauCeti.Place F K | P.degree = 1} = (C.biUnion Rset : Set _) := by
        ext P
        simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe,
          Rset, Finset.mem_filter, hPset_mem]
        constructor
        · intro hPdeg
          obtain ⟨a, ha⟩ := exists_center_of_degree_eq_one x y hPdeg
          refine ⟨a, ?_, ha, hPdeg⟩
          simp only [C, mem_projZeroFinset]
          exact ⟨ha.isNormalizedProj, ha.homEval_eq_zero hfxy⟩
        · rintro ⟨_, _, _, hPdeg⟩
          exact hPdeg
      rw [TauCeti.rationalPlaceCard_def, hset, Set.ncard_coe_finset,
        Finset.card_biUnion hRset_disj]
    set delta : ℕ := ∑ a ∈ C, ((∑ P ∈ Pset a, P.degree) - 1)
    have hfiber_diff : ∀ a ∈ C,
        |(1 : ℤ) - ((Rset a).card : ℤ)| ≤
          (((∑ P ∈ Pset a, P.degree) - 1 : ℕ) : ℤ) := by
      intro a ha
      have hsum_ge : (Rset a).card ≤ ∑ P ∈ Pset a, P.degree := by
        calc (Rset a).card = ∑ _P ∈ Rset a, 1 := by simp
          _ = ∑ P ∈ Rset a, P.degree :=
              Finset.sum_congr rfl fun P hP ↦ (Finset.mem_filter.mp hP).2.symm
          _ ≤ ∑ P ∈ Pset a, P.degree :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      rcases Nat.eq_zero_or_pos (Rset a).card with hr0 | hrpos
      · obtain ⟨P, hP⟩ := hPset_nonempty a ha
        have _ : Module.Finite F P.ResidueField := P.finiteDimensional_residueField hK
        have hP_ge1 : 1 ≤ P.degree := P.one_le_degree
        have hP_ne1 : P.degree ≠ 1 := by
          intro h1
          have hmem : P ∈ Rset a := Finset.mem_filter.mpr ⟨hP, h1⟩
          have hpos : 0 < (Rset a).card := Finset.card_pos.mpr ⟨P, hmem⟩
          omega
        have hsum_ge2 : 2 ≤ ∑ Q ∈ Pset a, Q.degree :=
          (by omega : 2 ≤ P.degree).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hP)
        rw [hr0]; norm_num; omega
      · rw [abs_le]
        constructor <;> omega
    have hC_sub_N : |(C.card : ℤ) - (TauCeti.rationalPlaceCard hK : ℤ)| ≤ (delta : ℤ) := by
      have hdiff_eq : (C.card : ℤ) - (TauCeti.rationalPlaceCard hK : ℤ) =
          ∑ a ∈ C, ((1 : ℤ) - ((Rset a).card : ℤ)) := by
        rw [hrat_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          Nat.cast_sum]
      rw [hdiff_eq]
      calc |∑ a ∈ C, ((1 : ℤ) - ((Rset a).card : ℤ))|
          ≤ ∑ a ∈ C, |(1 : ℤ) - ((Rset a).card : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ C, (((∑ P ∈ Pset a, P.degree) - 1 : ℕ) : ℤ) :=
            Finset.sum_le_sum hfiber_diff
        _ = (delta : ℤ) := by rw [Nat.cast_sum]
    have hHW := TauCeti.abs_rationalPlaceCount_sub_le_two_mul_genus_mul_sqrt hK hex
    rw [Nat.card_eq_fintype_card] at hHW
    have hgap := two_mul_genus_add_delta_le hK hex hf.ne_zero hd2 hgen hfxy Pset
      hPset_center hPset_nonempty
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hC_sub_N_real :
        |(C.card : ℝ) - (TauCeti.rationalPlaceCard hK : ℝ)| ≤ (delta : ℝ) := by
      exact_mod_cast hC_sub_N
    have hgap_real : 2 * ((TauCeti.genus F K : ℝ) + (delta : ℝ)) ≤
        ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
      have hcast : (((d - 1) * (d - 2) : ℕ) : ℝ) = ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub hd2]
        norm_num
      rw [← hcast]
      exact_mod_cast hgap
    have htri : |(C.card : ℝ) - ((q : ℝ) + 1)| ≤
        |(C.card : ℝ) - (TauCeti.rationalPlaceCard hK : ℝ)| +
          |(TauCeti.rationalPlaceCard hK : ℝ) - ((q : ℝ) + 1)| := by
      have : (C.card : ℝ) - ((q : ℝ) + 1) =
          ((C.card : ℝ) - (TauCeti.rationalPlaceCard hK : ℝ)) +
            ((TauCeti.rationalPlaceCard hK : ℝ) - ((q : ℝ) + 1)) := by ring
      rw [this]; exact abs_add_le _ _
    have hdelta_le : (delta : ℝ) ≤ 2 * (delta : ℝ) * Real.sqrt (q : ℝ) := by
      have hdn : (0 : ℝ) ≤ (delta : ℝ) := Nat.cast_nonneg delta
      nlinarith
    have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
    have hmul : 2 * ((TauCeti.genus F K : ℝ) + (delta : ℝ)) * Real.sqrt (q : ℝ) ≤
        ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) :=
      mul_le_mul_of_nonneg_right hgap_real hsqrt_nonneg
    linarith

end ProjectiveClosureBound

/-! ### 2. Homogeneous Projective Plane Curve Aubry--Perret Bound -/

section HomogeneousProjectiveBound

private lemma IsNormalizedProj.ne_zero {F : Type*} [Zero F] [One F] [NeZero (1 : F)]
    {a : Fin 3 → F} (ha : IsNormalizedProj a) : a ≠ 0 := by
  intro h0
  rcases ha with h2 | ⟨_, h1⟩ | ⟨_, _, h0'⟩
  · exact one_ne_zero (h2.symm.trans (congrFun h0 2))
  · exact one_ne_zero (h1.symm.trans (congrFun h0 1))
  · exact one_ne_zero (h0'.symm.trans (congrFun h0 0))

private noncomputable def normalizeUnit {F : Type*} [Field F] (v : Fin 3 → F) (hv : v ≠ 0) :
    Fˣ := by
  classical
  exact if hv2 : v 2 ≠ 0 then (Units.mk0 (v 2) hv2)⁻¹
    else if hv1 : v 1 ≠ 0 then (Units.mk0 (v 1) hv1)⁻¹
    else (Units.mk0 (v 0) (fun hv0 ↦ hv <| _root_.funext fun i ↦ by
      fin_cases i
      · exact hv0
      · exact not_ne_iff.mp hv1
      · exact not_ne_iff.mp hv2))⁻¹

private noncomputable def normalizeVec {F : Type*} [Field F] (v : Fin 3 → F) (hv : v ≠ 0) :
    Fin 3 → F :=
  normalizeUnit v hv • v

private lemma normalizeVec_isNormalizedProj {F : Type*} [Field F]
    (v : Fin 3 → F) (hv : v ≠ 0) :
    IsNormalizedProj (normalizeVec v hv) := by
  classical
  unfold normalizeVec normalizeUnit
  split_ifs with hv2 hv1
  · exact Or.inl (by simp [Units.smul_def, inv_mul_cancel₀ hv2])
  · exact Or.inr (Or.inl ⟨by simp [not_ne_iff.mp hv2],
      by simp [Units.smul_def, inv_mul_cancel₀ hv1]⟩)
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv <| _root_.funext fun i ↦ by
      fin_cases i
      · exact h0
      · exact not_ne_iff.mp hv1
      · exact not_ne_iff.mp hv2
    exact Or.inr (Or.inr ⟨by simp [not_ne_iff.mp hv2],
      by simp [not_ne_iff.mp hv1],
      by simp [Units.smul_def, inv_mul_cancel₀ hv0]⟩)

private lemma normalizeVec_smul {F : Type*} [Field F]
    (c : Fˣ) (v : Fin 3 → F) (hv : v ≠ 0) :
    normalizeVec (c • v) (smul_ne_zero c.ne_zero hv) = normalizeVec v hv := by
  classical
  ext i
  by_cases hv2 : v 2 = 0 <;> by_cases hv1 : v 1 = 0 <;>
    simp [normalizeVec, normalizeUnit, Units.smul_def, hv2, hv1, mul_assoc]

private lemma normalizeVec_of_isNormalizedProj {F : Type*} [Field F]
    {a : Fin 3 → F} (ha : IsNormalizedProj a) :
    normalizeVec a ha.ne_zero = a := by
  classical
  unfold normalizeVec normalizeUnit
  rcases ha with ha2 | ⟨ha2, ha1⟩ | ⟨ha2, ha1, ha0⟩
  · simp [ha2]
  · simp [ha2, ha1]
  · simp [ha2, ha1, ha0]

private lemma normalizeVec_congr {F : Type*} [Field F] {v w : Fin 3 → F}
    (hvw : v = w) (hv : v ≠ 0) (hw : w ≠ 0) :
    normalizeVec v hv = normalizeVec w hw := by
  subst hvw; rfl

private noncomputable def normalizedProjEquiv (F : Type*) [Field F] :
    {a : Fin 3 → F // IsNormalizedProj a} ≃ Projectivization F (Fin 3 → F) where
  toFun a := Projectivization.mk F a.1 a.2.ne_zero
  invFun x := ⟨normalizeVec x.rep x.rep_ne_zero, normalizeVec_isNormalizedProj x.rep x.rep_ne_zero⟩
  left_inv a := by
    apply Subtype.ext
    dsimp only
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F a.1 a.2.ne_zero
    have hsmul := normalizeVec_congr hc.symm
      (Projectivization.mk F a.1 a.2.ne_zero).rep_ne_zero (smul_ne_zero c.ne_zero a.2.ne_zero)
    rw [hsmul, normalizeVec_smul c a.1 a.2.ne_zero, normalizeVec_of_isNormalizedProj a.2]
  right_inv x := by
    conv_rhs => rw [← x.mk_rep]
    exact (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr
      ⟨normalizeUnit x.rep x.rep_ne_zero, rfl⟩

private lemma homEvalDeg_dehomogenize_two {R : Type*} [CommSemiring R] {d : ℕ}
    {G : MvPolynomial (Fin 3) R} (hG : G.IsHomogeneous d) (a : Fin 3 → R) :
    homEvalDeg d (TauCeti.dehomogenize 2 G) a = aeval a G := by
  conv_lhs => rw [G.as_sum, map_sum, homEvalDeg_finset_sum]
  conv_rhs => rw [G.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : s 0 + s 1 + s 2 = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using
      hG (mem_support_iff.mp hs)
  rw [TauCeti.dehomogenize_monomial, homEvalDeg_monomial, aeval_monomial,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three,
    Algebra.algebraMap_self, RingHom.id_apply]
  have h20 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have h21 : (2 : Fin 3).succAbove 1 = 1 := by decide
  change G.coeff s * (a 0 ^ s ((2 : Fin 3).succAbove 0) * a 1 ^ s ((2 : Fin 3).succAbove 1) *
      a 2 ^ (d - (s ((2 : Fin 3).succAbove 0) + s ((2 : Fin 3).succAbove 1)))) =
    G.coeff s * (a 0 ^ s 0 * a 1 ^ s 1 * a 2 ^ s 2)
  rw [h20, h21, show d - (s 0 + s 1) = s 2 by omega]

private lemma totalDegree_dehomogenize_two_eq {F : Type*} [Field F] {d : ℕ}
    {G : MvPolynomial (Fin 3) F} (hG : G.IsHomogeneous d) (hX2 : ¬ X 2 ∣ G) :
    (TauCeti.dehomogenize 2 G).totalDegree = d := by
  refine le_antisymm ((TauCeti.totalDegree_dehomogenize_le 2 G).trans hG.totalDegree_le) ?_
  have hρ : TauCeti.restrictCoordZero 2 G ≠ 0 :=
    (TauCeti.restrictCoordZero_eq_zero_iff_X_dvd 2 G).not.mpr hX2
  have hex : ∃ s ∈ G.support, TauCeti.restrictCoordZero 2 (monomial s (G.coeff s)) ≠ 0 := by
    by_contra! hall
    apply hρ
    conv_lhs => rw [G.as_sum, map_sum]
    exact Finset.sum_eq_zero hall
  obtain ⟨s, hs, hsρ⟩ := hex
  rw [TauCeti.restrictCoordZero_monomial] at hsρ
  have hs2 : s 2 = 0 := by
    by_contra hne
    simp [hne] at hsρ
  have hdeg : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hG (mem_support_iff.mp hs)
  let u : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (s ∘ (2 : Fin 3).succAbove)
  have hu_mem : u ∈ (TauCeti.dehomogenize 2 G).support := by
    rw [mem_support_iff, TauCeti.coeff_dehomogenize_of_isHomogeneous hG 2 hdeg]
    exact mem_support_iff.mp hs
  have h20 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have h21 : (2 : Fin 3).succAbove 1 = 1 := by decide
  have hsum_deg : s 0 + s 1 + s 2 = d := by
    simpa [Finsupp.degree_eq_sum, Fin.sum_univ_three] using hdeg
  have hu_deg : u 0 + u 1 = d := by
    have h0 : u 0 = s 0 := by simp [u, h20]
    have h1 : u 1 = s 1 := by simp [u, h21]
    omega
  have hle : u.sum (fun _ e ↦ e) ≤ (TauCeti.dehomogenize 2 G).totalDegree :=
    le_totalDegree hu_mem
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, hu_deg] at hle
  exact hle

/-- Every nonzero linear homogeneous ternary polynomial $G \in F[X_0, X_1, X_2]$ over a finite
field $F$ of cardinality $q = |F|$ has exactly $q + 1$ projective zeros in $\mathbb{P}_F(F^3)$. -/
theorem natCard_projectiveZeroSet_of_isHomogeneous_one
    {F : Type*} [Field F] [Fintype F] {G : MvPolynomial (Fin 3) F}
    (hG : G.IsHomogeneous 1) (hG0 : G ≠ 0) :
    Nat.card (G.projectiveZeroSet F) = Fintype.card F + 1 := by
  classical
  have hGdeg : G.totalDegree = 1 := hG.totalDegree hG0
  obtain ⟨i, hi⟩ := exists_coeff_single_one_ne_zero_of_totalDegree_eq_one hGdeg
  rw [hG.natCard_projectiveZeroSet_eq_add F i]
  set c : F := G.coeff (Finsupp.single i 1)
  set a : Fin 2 → F := fun k ↦ G.coeff (Finsupp.single (i.succAbove k) 1)
  have hG_eq : G = ∑ j : Fin 3, C (G.coeff (Finsupp.single j 1)) * X j := by
    have h := eq_C_add_sum_C_mul_X_of_totalDegree_le_one hGdeg.le
    have hc0 : G.coeff 0 = 0 := hG.coeff_eq_zero (by simp)
    simpa [hc0] using h
  have hf_aff : TauCeti.dehomogenize i G = C c + (C (a 0) * X 0 + C (a 1) * X 1) := by
    conv_lhs => rw [hG_eq, map_sum, Fin.sum_univ_succAbove _ i]
    simp only [map_mul, algHom_C, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, mul_one,
      Fin.insertNth_apply_succAbove, Fin.sum_univ_two, c, a]
    rfl
  have hρ : TauCeti.restrictCoordZero i G = C (a 0) * X 0 + C (a 1) * X 1 := by
    conv_lhs => rw [hG_eq, map_sum, Fin.sum_univ_succAbove _ i]
    simp only [map_mul, algHom_C, TauCeti.restrictCoordZero_X, Fin.insertNth_apply_same, mul_zero,
      zero_add, Fin.insertNth_apply_succAbove, Fin.sum_univ_two, a]
    rfl
  by_cases ha : a 0 = 0 ∧ a 1 = 0
  · have hf_c : TauCeti.dehomogenize i G = C c := by simp [hf_aff, ha.1, ha.2]
    have hρ_0 : TauCeti.restrictCoordZero i G = 0 := by simp [hρ, ha.1, ha.2]
    have hemp : IsEmpty {x : Fin 2 → F //
        _root_.MvPolynomial.aeval x (TauCeti.dehomogenize i G) = 0} :=
      ⟨fun ⟨x, hx⟩ ↦ hi (by simpa [hf_c] using hx)⟩
    have hcard_inf : Nat.card ((TauCeti.restrictCoordZero i G).projectiveZeroSet F) =
        1 + Fintype.card F := by
      rw [hρ_0, projectiveZeroSet_zero, Nat.card_coe_set_eq, Set.ncard_univ,
        Projectivization.card_of_finrank F (Fin 2 → F) (Module.finrank_fin_fun F),
        Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
        Fintype.card_eq_nat_card]
    rw [Nat.card_eq_zero.mpr (Or.inl hemp), hcard_inf]
    omega
  · set f : MvPolynomial (Fin 2) F := TauCeti.dehomogenize i G
    set H : MvPolynomial (Fin 2) F := TauCeti.restrictCoordZero i G
    have ha_or : a 0 ≠ 0 ∨ a 1 ≠ 0 := not_and_or.mp ha
    have hf_deg : f.totalDegree = 1 := by
      refine le_antisymm ((TauCeti.totalDegree_dehomogenize_le i G).trans hGdeg.le) ?_
      rcases ha_or with ha0 | ha1
      · have h0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦
          one_ne_zero (α := ℕ) (by simpa using DFunLike.congr_fun h 0)
        have hmem : Finsupp.single (0 : Fin 2) 1 ∈ f.support := by
          simp [hf_aff, h0, ha0]
        simpa using le_totalDegree hmem
      · have h0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦
          one_ne_zero (α := ℕ) (by simpa using DFunLike.congr_fun h 1)
        have hmem : Finsupp.single (1 : Fin 2) 1 ∈ f.support := by
          simp [hf_aff, h0, ha1]
        simpa using le_totalDegree hmem
    have hcard_aff : Nat.card {x : Fin 2 → F // _root_.MvPolynomial.aeval x f = 0} =
        Fintype.card F := by
      have heqv : {x : Fin 2 → F // _root_.MvPolynomial.aeval x f = 0} ≃
          {x : Fin 2 → F // eval x f = 0} :=
        Equiv.subtypeEquivRight fun x ↦ by rw [aeval_eq_eval]
      rw [Nat.card_congr heqv, ← affineHypersurfaceCard_eq_natCard,
        affineHypersurfaceCard_of_totalDegree_eq_one hf_deg, Fintype.card_fin]
      simp
    have hcard_inf : Nat.card (H.projectiveZeroSet F) = 1 := by
      let v₀ : Fin 2 → F := ![-a 1, a 0]
      have hv₀ : v₀ ≠ 0 := fun h0 ↦ ha
        ⟨by simpa [v₀] using congrFun h0 1,
          neg_eq_zero.mp (by simpa [v₀] using congrFun h0 0)⟩
      have hv₀_eval : _root_.MvPolynomial.aeval v₀ H = 0 := by
        simp only [H, hρ, map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
          RingHom.id_apply, v₀, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      let p₀ : H.projectiveZeroSet F := ⟨Projectivization.mk F v₀ hv₀,
        ((hG.restrictCoordZero i).mem_projectiveZeroSet_mk_iff hv₀).mpr hv₀_eval⟩
      have huniq : Unique (H.projectiveZeroSet F) :=
        { default := p₀
          uniq := fun ⟨x, hx⟩ ↦ by
            apply Subtype.ext
            have hx_eval : _root_.MvPolynomial.aeval x.rep H = 0 :=
              ((hG.restrictCoordZero i).mem_projectiveZeroSet_iff_aeval_rep x).mp hx
            have hx01 : a 0 * x.rep 0 + a 1 * x.rep 1 = 0 := by
              simpa only [H, hρ, map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
                RingHom.id_apply] using hx_eval
            have hex_u : ∃ u : Fˣ, u • v₀ = x.rep := by
              rcases ha_or with ha0 | ha1
              · have hr0 : x.rep 1 / a 0 ≠ 0 := by
                  intro hr
                  have h1 : x.rep 1 = 0 := (div_eq_zero_iff.mp hr).resolve_right ha0
                  rw [h1, mul_zero, add_zero] at hx01
                  have h0 : x.rep 0 = 0 := (mul_eq_zero.mp hx01).resolve_left ha0
                  exact x.rep_ne_zero (_root_.funext fun k ↦ by fin_cases k <;> assumption)
                refine ⟨Units.mk0 (x.rep 1 / a 0) hr0, _root_.funext fun k ↦ ?_⟩
                rcases k with ⟨_ | _ | k, hk⟩
                · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
                  rw [hk0]
                  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0, v₀,
                    Matrix.cons_val_zero]
                  field_simp
                  linear_combination -hx01
                · have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
                  rw [hk1]
                  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0, v₀,
                    Matrix.cons_val_one]
                  exact div_mul_cancel₀ _ ha0
                · omega
              · have hr0 : -x.rep 0 / a 1 ≠ 0 := by
                  intro hr
                  have h0 : x.rep 0 = 0 :=
                    neg_eq_zero.mp ((div_eq_zero_iff.mp hr).resolve_right ha1)
                  rw [h0, mul_zero, zero_add] at hx01
                  have h1 : x.rep 1 = 0 := (mul_eq_zero.mp hx01).resolve_left ha1
                  exact x.rep_ne_zero (_root_.funext fun k ↦ by fin_cases k <;> assumption)
                refine ⟨Units.mk0 (-x.rep 0 / a 1) hr0, _root_.funext fun k ↦ ?_⟩
                rcases k with ⟨_ | _ | k, hk⟩
                · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
                  rw [hk0]
                  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0, v₀,
                    Matrix.cons_val_zero]
                  field_simp
                · have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
                  rw [hk1]
                  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0, v₀,
                    Matrix.cons_val_one]
                  field_simp
                  dsimp
                  linear_combination -hx01
                · omega
            exact x.mk_rep.symm.trans
              ((Projectivization.mk_eq_mk_iff F x.rep v₀ x.rep_ne_zero hv₀).mpr hex_u) }
      exact Nat.card_unique
    rw [hcard_aff, hcard_inf]

/-- **Projective Aubry--Perret Singular Plane Curve Point-Count Theorem**: for every finite field
$F$ of cardinality $q = |F|$, every $d \in \mathbb{N}$, and every geometrically irreducible
homogeneous ternary polynomial $G \in F[X_0, X_1, X_2]$ of degree $d$, the projective zero set
$V_{\mathbb{P}}(G)(F) \subseteq \mathbb{P}_F(F^3)$ satisfies
$$| |V_{\mathbb{P}}(G)(F)| - (q + 1) | \le (d - 1)(d - 2)\sqrt{q}.$$ -/
theorem abs_natCard_projectiveZeroSet_sub_card_le_aubryPerret
    {F : Type u} [Field F] [Fintype F] {d : ℕ} {G : MvPolynomial (Fin 3) F}
    (hG : G.IsHomogeneous d) (hGirr : G.IsAbsolutelyIrreducible) :
    |(Nat.card (G.projectiveZeroSet F) : ℝ) - ((Fintype.card F : ℝ) + 1)| ≤
      ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (Fintype.card F) := by
  classical
  have hG0 : G ≠ 0 := hGirr.ne_zero
  have hGdeg : G.totalDegree = d := hG.totalDegree hG0
  have hd_pos : 1 ≤ d := hGdeg ▸ hGirr.totalDegree_pos
  rcases eq_or_lt_of_le hd_pos with rfl | hd2
  · rw [natCard_projectiveZeroSet_of_isHomogeneous_one hG hG0]
    simp
  · have hdeg_zero : ∀ {U : MvPolynomial (Fin 3) F}, IsUnit U → U.totalDegree = 0 := by
      rintro U ⟨u, rfl⟩
      have hsum : (u : MvPolynomial (Fin 3) F).totalDegree +
          ((u⁻¹ : (MvPolynomial (Fin 3) F)ˣ) : MvPolynomial (Fin 3) F).totalDegree = 0 := by
        rw [← totalDegree_mul_of_isDomain u.ne_zero u⁻¹.ne_zero, Units.mul_inv, totalDegree_one]
      omega
    have hX2 : ¬ X 2 ∣ G := by
      rintro ⟨Q, rfl⟩
      rcases hGirr.irreducible.isUnit_or_isUnit rfl with hU | hU
      · have h0 := hdeg_zero hU
        simp [totalDegree_X] at h0
      · have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hG0
        have h0 := hdeg_zero hU
        rw [totalDegree_mul_of_isDomain (X_ne_zero 2) hQ0, totalDegree_X, h0] at hGdeg
        omega
    set f : MvPolynomial (Fin 2) F := TauCeti.dehomogenize 2 G
    have hf : f.IsAbsolutelyIrreducible :=
      (isAbsolutelyIrreducible_dehomogenize_iff hG hX2).mpr hGirr
    have hf_deg : f.totalDegree = d := totalDegree_dehomogenize_two_eq hG hX2
    have hhom_eq : ∀ a : Fin 3 → F, homEval f a = aeval a G := by
      intro a
      have hhom_def : homEval f a = homEvalDeg f.totalDegree f a := rfl
      rw [hhom_def, hf_deg]
      exact homEvalDeg_dehomogenize_two hG a
    have hcard_eq : Nat.card (G.projectiveZeroSet F) = (projZeroFinset f).card := by
      let e₁ : {a : Fin 3 → F // a ∈ projZeroFinset f} ≃
          {a : {a : Fin 3 → F // IsNormalizedProj a} // a.1 ∈ projZeroFinset f} :=
        { toFun := fun a ↦ ⟨⟨a.1, (mem_projZeroFinset.mp a.2).1⟩, a.2⟩
          invFun := fun a ↦ ⟨a.1.1, a.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let e₂ : {a : {a : Fin 3 → F // IsNormalizedProj a} // a.1 ∈ projZeroFinset f} ≃
          G.projectiveZeroSet F :=
        Equiv.subtypeEquiv (normalizedProjEquiv F) fun a ↦ by
          change a.1 ∈ projZeroFinset f ↔
            Projectivization.mk F a.1 a.2.ne_zero ∈ G.projectiveZeroSet F
          rw [mem_projZeroFinset, hG.mem_projectiveZeroSet_mk_iff a.2.ne_zero, hhom_eq]
          exact and_iff_right a.2
      rw [← Nat.card_congr (e₁.trans e₂), Nat.card_eq_fintype_card, Fintype.card_coe]
    have hbound := card_projZeroFinset_sub_card_le_aubryPerret hf
    rw [← hcard_eq, hf_deg] at hbound
    exact hbound

end HomogeneousProjectiveBound

end MvPolynomial
