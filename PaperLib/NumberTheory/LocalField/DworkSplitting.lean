module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import TauCeti.NumberTheory.LocalField.Norm.Basic
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.RootsOfUnity.Cyclotomic
public import TauCeti.NumberTheory.LocalField.TotallyRamified

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Wilson
import TauCeti.NumberTheory.Cyclotomic.Irreducible

/-!
# Dwork's Splitting Element and Non-Commutative Binomial Congruences

For every prime $p$, the cyclotomic extension $K = \mathbb{Q}_p(\zeta_p)$
(`CyclotomicField p ℚ_[p]`) is a totally ramified local field extension of $\mathbb{Q}_p$ of
degree $p - 1$ with residue field $\kappa_K \simeq \mathbb{F}_p$, uniformizer $\zeta_p - 1$, and
Dwork splitting element $\pi \in \mathcal{O}_K$ (`DworkSplitting.dworkPi p`) satisfying
$\pi^{p - 1} = -p$ and $\zeta_p \equiv 1 + \pi \pmod{\pi^2}$.

Over any associative (possibly non-commutative) ring $R$ with a central element $\pi \in R$
satisfying $\pi^{p - 1} = -p$, Dwork's binomial congruence shows that for all $\alpha, \beta \in R$,
$(1 + \pi \alpha + \pi^2 \beta)^p \equiv 1 + \pi^p (\alpha^p - \alpha) \pmod{\pi^{p + 1} R}$,
together with the ultrametric norm estimate
$\|(1 + \pi \alpha + \pi^2 \beta)^p - (1 + \pi^p (\alpha^p - \alpha))\| \le \|\pi\|^{p + 1}$
whenever $\|\pi\|, \|\alpha\|, \|\beta\| \le 1$.

## Main declarations

* `DworkSplitting.zetaP`, `DworkSplitting.isPrimitiveRoot_zetaP`,
  `DworkSplitting.zetaP_mem_integerRing`, `DworkSplitting.integerZetaP`: distinguished primitive
  $p$-th root of unity in `CyclotomicField p ℚ_[p]` and its integral element in
  `𝒪[CyclotomicField p ℚ_[p]]`.
* `DworkSplitting.finrank_cyclotomic_ratPadic`, `DworkSplitting.inertiaDegree_cyclotomic_ratPadic`,
  `DworkSplitting.ramificationIndex_cyclotomic_ratPadic`,
  `DworkSplitting.isTotallyRamified_cyclotomic_ratPadic`,
  `DworkSplitting.cyclotomicRatPadicResidueFieldEquivZMod`,
  `DworkSplitting.natCard_residueField_cyclotomic_ratPadic`,
  `DworkSplitting.fintypeCard_residueField_cyclotomic_ratPadic`: degree, ramification, and residue
  field of `CyclotomicField p ℚ_[p]` over `ℚ_[p]`.
* `DworkSplitting.prod_one_sub_zetaP_pow`, `DworkSplitting.dworkPi`,
  `DworkSplitting.dworkPi_pow_pred`, `DworkSplitting.dworkPi_irreducible`,
  `DworkSplitting.zetaP_sub_one_sub_dworkPi_mem_sq`,
  `DworkSplitting.normalizedAbsoluteValue_dworkPi`, `DworkSplitting.norm_dworkPi`,
  `DworkSplitting.algebraicExtension_norm_dworkPi_pow_pred`,
  `DworkSplitting.algebraicExtension_norm_dworkPi`, `DworkSplitting.dworkPi_spec`: Dwork's
  splitting element $\pi$ with $\pi^{p - 1} = -p$.
* `DworkSplitting.dwork_binom_congr`, `DworkSplitting.dwork_binom_congr_algebra`,
  `DworkSplitting.norm_dwork_binom_sub_le`, `DworkSplitting.norm_dwork_binom_sub_le_cyclotomic`,
  `DworkSplitting.algebraicExtension_norm_dwork_binom_sub_le_cyclotomic`,
  `DworkSplitting.norm_dwork_binom_sub_le_normedAlgebra`: non-commutative Dwork binomial congruence
  and ultrametric norm bounds.
* `DworkSplitting.dwork_binom_matrix_witness_three`,
  `DworkSplitting.dwork_binom_matrix_not_sq_witness_three`,
  `DworkSplitting.dwork_binom_matrix_witness_two`: concrete non-commuting $2 \times 2$ matrix
  witnesses at $p = 3$ and $p = 2$.
-/

public section

open Polynomial ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped NNReal NNRat

namespace DworkSplitting

/-! ### 1. Local-field structure and invariants of `CyclotomicField p ℚ_[p]` -/

section CyclotomicFieldSetup

variable (p : ℕ) [Fact p.Prime]

scoped instance instFiniteDimensionalCyclotomicRatPadic :
    FiniteDimensional ℚ_[p] (CyclotomicField p ℚ_[p]) :=
  IsCyclotomicExtension.finiteDimensional {p} ℚ_[p] (CyclotomicField p ℚ_[p])

scoped instance instIsGaloisCyclotomicRatPadic :
    IsGalois ℚ_[p] (CyclotomicField p ℚ_[p]) :=
  IsCyclotomicExtension.isGalois {p} ℚ_[p] (CyclotomicField p ℚ_[p])

/-- Scoped $p$-adic valuative relation on the $p$-th cyclotomic extension of $\mathbb{Q}_p$. -/
noncomputable scoped instance instValuativeRelCyclotomicFieldRatPadic :
    ValuativeRel (CyclotomicField p ℚ_[p]) :=
  TauCeti.algebraicExtensionValuativeRel ℚ_[p] (CyclotomicField p ℚ_[p])

/-- Scoped $p$-adic normed-field topology on the $p$-th cyclotomic extension of $\mathbb{Q}_p$. -/
noncomputable scoped instance instTopologicalSpaceCyclotomicFieldRatPadic :
    TopologicalSpace (CyclotomicField p ℚ_[p]) :=
  TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] (CyclotomicField p ℚ_[p])

scoped instance instValuativeExtensionCyclotomicRatPadic :
    ValuativeExtension ℚ_[p] (CyclotomicField p ℚ_[p]) :=
  TauCeti.algebraicExtension_valuativeExtension ℚ_[p] (CyclotomicField p ℚ_[p])

scoped instance instIsNonarchimedeanLocalFieldCyclotomicRatPadic :
    IsNonarchimedeanLocalField (CyclotomicField p ℚ_[p]) :=
  TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] (CyclotomicField p ℚ_[p])

/-- The distinguished primitive $p$-th root of unity in `CyclotomicField p ℚ_[p]`. -/
@[expose] noncomputable def zetaP : CyclotomicField p ℚ_[p] :=
  IsCyclotomicExtension.zeta p ℚ_[p] (CyclotomicField p ℚ_[p])

/-- Definitional unfolding of `zetaP`. -/
theorem zetaP_def : zetaP p = IsCyclotomicExtension.zeta p ℚ_[p] (CyclotomicField p ℚ_[p]) := rfl

/-- `zetaP p` is a primitive $p$-th root of unity. -/
theorem isPrimitiveRoot_zetaP : IsPrimitiveRoot (zetaP p) p :=
  IsCyclotomicExtension.zeta_spec p ℚ_[p] (CyclotomicField p ℚ_[p])

/-- Raising `zetaP p` to the $p$-th power gives $1$. -/
@[simp]
theorem zetaP_pow : zetaP p ^ p = 1 :=
  (isPrimitiveRoot_zetaP p).pow_eq_one

/-- At $p = 2$, the distinguished root of unity `zetaP 2` equals $-1$. -/
@[simp]
theorem zetaP_two : zetaP 2 = -1 :=
  (isPrimitiveRoot_zetaP 2).eq_neg_one_of_two_right

/-- `zetaP p` lies in the ring of integers `𝒪[CyclotomicField p ℚ_[p]]`. -/
theorem zetaP_mem_integerRing : zetaP p ∈ 𝒪[CyclotomicField p ℚ_[p]] := by
  refine (Valuation.mem_integer_iff (valuation (CyclotomicField p ℚ_[p])) (zetaP p)).mpr ?_
  by_contra! hgt
  have hppos : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  exact (one_lt_pow₀ hgt hppos).ne' (by rw [← map_pow, zetaP_pow, map_one])

/-- The distinguished primitive $p$-th root of unity as an integral element of
`𝒪[CyclotomicField p ℚ_[p]]`. -/
@[expose] noncomputable def integerZetaP : 𝒪[CyclotomicField p ℚ_[p]] :=
  ⟨zetaP p, zetaP_mem_integerRing p⟩

/-- Coercion of `integerZetaP p` to `CyclotomicField p ℚ_[p]` equals `zetaP p`. -/
@[simp]
theorem coe_integerZetaP : ((integerZetaP p : 𝒪[CyclotomicField p ℚ_[p]]) :
    CyclotomicField p ℚ_[p]) = zetaP p := rfl

/-- Raising `integerZetaP p` to the $p$-th power gives $1$. -/
@[simp]
theorem integerZetaP_pow : integerZetaP p ^ p = 1 :=
  Subtype.ext (by simp)

/-- The extension `CyclotomicField p ℚ_[p] / ℚ_[p]` has degree $p - 1$. -/
@[simp]
theorem finrank_cyclotomic_ratPadic :
    Module.finrank ℚ_[p] (CyclotomicField p ℚ_[p]) = p - 1 := by
  have : IsCyclotomicExtension {p ^ (0 + 1)} ℚ_[p] (CyclotomicField p ℚ_[p]) := by
    simpa using (inferInstance : IsCyclotomicExtension {p} ℚ_[p] (CyclotomicField p ℚ_[p]))
  simpa using TauCeti.finrank_cyclotomic_prime_pow_ratPadic p (CyclotomicField p ℚ_[p]) 0

/-- Product identity $\prod_{k=1}^{p-1} (1 - \zeta_p^k) = p$ in `CyclotomicField p ℚ_[p]`. -/
theorem prod_one_sub_zetaP_pow :
    ∏ k ∈ Finset.Ico 1 p, (1 - zetaP p ^ k) = (p : CyclotomicField p ℚ_[p]) := by
  classical
  have hp : p.Prime := Fact.out
  have hζ := isPrimitiveRoot_zetaP p
  have hcyc : (cyclotomic p (CyclotomicField p ℚ_[p])).eval 1 =
      ∏ ξ ∈ primitiveRoots p (CyclotomicField p ℚ_[p]), (1 - ξ) := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
  rw [Polynomial.eval_one_cyclotomic_prime] at hcyc
  rw [hcyc]
  refine Finset.prod_bij (fun k _ ↦ zetaP p ^ k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.1 hk).1
    have hk2 : k < p := (Finset.mem_Ico.1 hk).2
    have hcop : k.Coprime p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk1 hk2)).symm
    exact (mem_primitiveRoots hp.pos).2 (hζ.pow_of_coprime k hcop)
  · intro a ha b hb hab
    exact hζ.pow_inj (Finset.mem_Ico.1 ha).2 (Finset.mem_Ico.1 hb).2 hab
  · intro ξ hξ
    have hξp : IsPrimitiveRoot ξ p := (mem_primitiveRoots hp.pos).1 hξ
    obtain ⟨k, hkp, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξp.pow_eq_one
    refine ⟨k, Finset.mem_Ico.2 ⟨?_, hkp⟩, rfl⟩
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    exact hξp.ne_one hp.one_lt (pow_zero _)

/-- The field norm of $1 - \zeta_p$ from `CyclotomicField p ℚ_[p]` to `ℚ_[p]` equals $p$. -/
theorem norm_one_sub_zetaP :
    Algebra.norm ℚ_[p] (1 - zetaP p) = (p : ℚ_[p]) := by
  by_cases hp : p = 2
  · subst hp
    have h2 : 1 - zetaP 2 = algebraMap ℚ_[2] (CyclotomicField 2 ℚ_[2]) 2 := by
      rw [zetaP_two, map_ofNat]
      ring
    rw [h2, Algebra.norm_algebraMap, finrank_cyclotomic_ratPadic]
    norm_num
  · have hirr : Irreducible (cyclotomic p ℚ_[p]) := by
      simpa using TauCeti.irreducible_cyclotomic_prime_pow_ratPadic p 1
    have hnorm :=
      IsCyclotomicExtension.norm_zeta_sub_one_of_prime_ne_two (CyclotomicField p ℚ_[p]) hirr hp
    have hodd : Odd p := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp
    have heven : Even (p - 1) := by
      obtain ⟨k, rfl⟩ := hodd
      exact ⟨k, by omega⟩
    have hneg : 1 - zetaP p = algebraMap ℚ_[p] (CyclotomicField p ℚ_[p]) (-1) * (zetaP p - 1) := by
      simp only [map_neg, map_one]
      ring
    rw [hneg, map_mul, Algebra.norm_algebraMap, finrank_cyclotomic_ratPadic,
      heven.neg_one_pow, one_mul]
    exact hnorm

private theorem irreducible_one_sub_and_inertiaDegree :
    Irreducible (1 - integerZetaP p) ∧
      TauCeti.inertiaDegree ℚ_[p] (CyclotomicField p ℚ_[p]) = 1 :=
  TauCeti.irreducible_and_inertiaDegree_eq_one_of_norm (1 - integerZetaP p) (p : 𝒪[ℚ_[p]])
    (TauCeti.Padic.irreducible_natCast_self p) (by simpa using norm_one_sub_zetaP p)

/-- `1 - integerZetaP p` is a uniformizer of `𝒪[CyclotomicField p ℚ_[p]]`. -/
theorem irreducible_one_sub_integerZetaP : Irreducible (1 - integerZetaP p) :=
  (irreducible_one_sub_and_inertiaDegree p).1

/-- `integerZetaP p - 1` is a uniformizer of `𝒪[CyclotomicField p ℚ_[p]]`. -/
theorem irreducible_integerZetaP_sub_one : Irreducible (integerZetaP p - 1) :=
  Associated.irreducible ⟨-1, by simp [neg_sub]⟩ (irreducible_one_sub_integerZetaP p)

/-- The inertia degree of `CyclotomicField p ℚ_[p] / ℚ_[p]` is $1$. -/
@[simp]
theorem inertiaDegree_cyclotomic_ratPadic :
    TauCeti.inertiaDegree ℚ_[p] (CyclotomicField p ℚ_[p]) = 1 :=
  (irreducible_one_sub_and_inertiaDegree p).2

/-- `CyclotomicField p ℚ_[p]` is totally ramified over `ℚ_[p]`. -/
theorem isTotallyRamified_cyclotomic_ratPadic :
    TauCeti.IsTotallyRamified ℚ_[p] (CyclotomicField p ℚ_[p]) :=
  (TauCeti.isTotallyRamified_iff_inertiaDegree_eq_one ℚ_[p] (CyclotomicField p ℚ_[p])).2
    (inertiaDegree_cyclotomic_ratPadic p)

/-- The ramification index of `CyclotomicField p ℚ_[p] / ℚ_[p]` is $p - 1$. -/
@[simp]
theorem ramificationIndex_cyclotomic_ratPadic :
    TauCeti.ramificationIndex ℚ_[p] (CyclotomicField p ℚ_[p]) = p - 1 := by
  have hef := TauCeti.ramificationIndex_mul_inertiaDegree ℚ_[p] (CyclotomicField p ℚ_[p])
  rw [inertiaDegree_cyclotomic_ratPadic p, mul_one, finrank_cyclotomic_ratPadic p] at hef
  exact hef

/-- The residue field of `CyclotomicField p ℚ_[p]` is isomorphic as a ring to `ZMod p`. -/
@[expose] noncomputable def cyclotomicRatPadicResidueFieldEquivZMod :
    𝓀[CyclotomicField p ℚ_[p]] ≃+* ZMod p :=
  let f : 𝓀[ℚ_[p]] →+* 𝓀[CyclotomicField p ℚ_[p]] :=
    algebraMap 𝓀[ℚ_[p]] 𝓀[CyclotomicField p ℚ_[p]]
  have hbij : Function.Bijective f :=
    ⟨f.injective,
      (TauCeti.isTotallyRamified_iff_surjective_algebraMap_residueField ℚ_[p]
        (CyclotomicField p ℚ_[p])).1 (isTotallyRamified_cyclotomic_ratPadic p)⟩
  ((RingEquiv.ofBijective f hbij).symm.trans
    (IsLocalRing.ResidueField.mapEquiv (_root_.Padic.integerRingEquiv p))).trans
    PadicInt.residueField

/-- The residue field of `CyclotomicField p ℚ_[p]` has `Nat.card` equal to $p$. -/
@[simp]
theorem natCard_residueField_cyclotomic_ratPadic :
    Nat.card 𝓀[CyclotomicField p ℚ_[p]] = p := by
  rw [TauCeti.natCard_residueField ℚ_[p] (CyclotomicField p ℚ_[p]),
    inertiaDegree_cyclotomic_ratPadic p, pow_one, _root_.Padic.natCard_residueField]

/-- Any `Fintype` instance on `𝓀[CyclotomicField p ℚ_[p]]` has cardinality $p$. -/
theorem fintypeCard_residueField_cyclotomic_ratPadic
    [Fintype 𝓀[CyclotomicField p ℚ_[p]]] :
    Fintype.card 𝓀[CyclotomicField p ℚ_[p]] = p := by
  rw [← Nat.card_eq_fintype_card, natCard_residueField_cyclotomic_ratPadic p]

end CyclotomicFieldSetup

/-! ### 2. Wilson's theorem quotient and Dwork's splitting element -/

section DworkElement

variable (p : ℕ) [Fact p.Prime]

private noncomputable def dworkCofactor : 𝒪[CyclotomicField p ℚ_[p]] :=
  ∏ k ∈ Finset.Ico 1 p, ∑ j ∈ Finset.range k, integerZetaP p ^ j

private lemma one_sub_integerZetaP_pow_mul_dworkCofactor :
    (1 - integerZetaP p) ^ (p - 1) * dworkCofactor p =
      (p : 𝒪[CyclotomicField p ℚ_[p]]) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hpow : (1 - integerZetaP p) ^ (p - 1) =
      ∏ _k ∈ Finset.Ico 1 p, (1 - integerZetaP p) := by
    rw [Finset.prod_const, Nat.card_Ico]
  rw [dworkCofactor, hpow, ← Finset.prod_mul_distrib]
  apply Subtype.ext
  push_cast
  have hterm (k : ℕ) :
      (1 - zetaP p) * ∑ j ∈ Finset.range k, zetaP p ^ j = 1 - zetaP p ^ k := by
    rw [mul_comm, geom_sum_mul_neg]
  simpa [hterm] using prod_one_sub_zetaP_pow p

/-- $(1 - \zeta_p)^{p - 1}$ divides $p$ in `𝒪[CyclotomicField p ℚ_[p]]`. -/
theorem one_sub_integerZetaP_pow_dvd_natCast :
    (1 - integerZetaP p) ^ (p - 1) ∣ (p : 𝒪[CyclotomicField p ℚ_[p]]) :=
  ⟨dworkCofactor p, (one_sub_integerZetaP_pow_mul_dworkCofactor p).symm⟩

private lemma residue_integerZetaP :
    IsLocalRing.residue 𝒪[CyclotomicField p ℚ_[p]] (integerZetaP p) = 1 := by
  have hmem : 1 - integerZetaP p ∈ 𝓂[CyclotomicField p ℚ_[p]] :=
    (IsLocalRing.mem_maximalIdeal _).2 (irreducible_one_sub_integerZetaP p).not_isUnit
  have hres : IsLocalRing.residue 𝒪[CyclotomicField p ℚ_[p]] (1 - integerZetaP p) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 hmem
  rw [map_sub, map_one, sub_eq_zero] at hres
  exact hres.symm

private lemma residue_dworkCofactor :
    IsLocalRing.residue 𝒪[CyclotomicField p ℚ_[p]] (dworkCofactor p) = -1 := by
  have hres : IsLocalRing.residue 𝒪[CyclotomicField p ℚ_[p]] (dworkCofactor p) =
      ((Nat.factorial (p - 1) : ℕ) : 𝓀[CyclotomicField p ℚ_[p]]) := by
    rw [dworkCofactor, map_prod]
    have hfac : ∀ k ∈ Finset.Ico 1 p,
        IsLocalRing.residue 𝒪[CyclotomicField p ℚ_[p]]
          (∑ j ∈ Finset.range k, integerZetaP p ^ j) =
          (k : 𝓀[CyclotomicField p ℚ_[p]]) := by
      intro k _
      simp [map_sum, map_pow, residue_integerZetaP p]
    have hfact : ∏ i ∈ Finset.Ico 1 p, i = Nat.factorial (p - 1) := by
      have hp1 : p = (p - 1) + 1 := by
        have := (Fact.out : p.Prime).pos
        omega
      conv_lhs => rw [hp1]
      exact Finset.prod_Ico_id_eq_factorial (p - 1)
    rw [Finset.prod_congr rfl hfac, ← Nat.cast_prod, hfact]
  rw [hres]
  have e := cyclotomicRatPadicResidueFieldEquivZMod p
  apply e.injective
  rw [map_natCast, map_neg, map_one]
  exact ZMod.wilsons_lemma p

private lemma neg_dworkCofactor_sub_one_mem_maximalIdeal :
    -dworkCofactor p - 1 ∈ 𝓂[CyclotomicField p ℚ_[p]] := by
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_neg, map_one, residue_dworkCofactor]
  ring

private lemma coe_neg_dworkCofactor_eq_div :
    ((-dworkCofactor p : 𝒪[CyclotomicField p ℚ_[p]]) : CyclotomicField p ℚ_[p]) =
      -(p : CyclotomicField p ℚ_[p]) / (1 - zetaP p) ^ (p - 1) := by
  have hne : (1 - zetaP p) ^ (p - 1) ≠ 0 := by
    apply pow_ne_zero
    intro h0
    exact (irreducible_one_sub_integerZetaP p).ne_zero (Subtype.ext (by simpa using h0))
  have hmul : (1 - zetaP p) ^ (p - 1) *
      ((-dworkCofactor p : 𝒪[CyclotomicField p ℚ_[p]]) : CyclotomicField p ℚ_[p]) =
      -(p : CyclotomicField p ℚ_[p]) := by
    have hc := congrArg (fun x : 𝒪[CyclotomicField p ℚ_[p]] ↦
      -(x : CyclotomicField p ℚ_[p])) (one_sub_integerZetaP_pow_mul_dworkCofactor p)
    push_cast at hc
    simpa [mul_neg] using hc
  exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact hmul)

/-- The quotient $-p / (1 - \zeta_p)^{p - 1}$ belongs to `𝒪[CyclotomicField p ℚ_[p]]`. -/
theorem neg_natCast_div_one_sub_zetaP_pow_mem_integerRing :
    -(p : CyclotomicField p ℚ_[p]) / (1 - zetaP p) ^ (p - 1) ∈
      𝒪[CyclotomicField p ℚ_[p]] := by
  rw [← coe_neg_dworkCofactor_eq_div p]
  exact (-dworkCofactor p).2

/-- Modulo the maximal ideal `𝓂[CyclotomicField p ℚ_[p]]`, the integral quotient
$-p / (1 - \zeta_p)^{p - 1}$ is congruent to $1$. -/
theorem neg_natCast_div_one_sub_zetaP_pow_sub_one_mem_maximalIdeal :
    (⟨-(p : CyclotomicField p ℚ_[p]) / (1 - zetaP p) ^ (p - 1),
      neg_natCast_div_one_sub_zetaP_pow_mem_integerRing p⟩ :
        𝒪[CyclotomicField p ℚ_[p]]) - 1 ∈ 𝓂[CyclotomicField p ℚ_[p]] := by
  have heq : (⟨-(p : CyclotomicField p ℚ_[p]) / (1 - zetaP p) ^ (p - 1),
      neg_natCast_div_one_sub_zetaP_pow_mem_integerRing p⟩ :
        𝒪[CyclotomicField p ℚ_[p]]) = -dworkCofactor p :=
    Subtype.ext (coe_neg_dworkCofactor_eq_div p).symm
  rw [heq]
  exact neg_dworkCofactor_sub_one_mem_maximalIdeal p

private lemma isUnit_pred_integerRing :
    IsUnit ((p - 1 : ℕ) : 𝒪[CyclotomicField p ℚ_[p]]) := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
  intro h0
  have he := congrArg (cyclotomicRatPadicResidueFieldEquivZMod p) h0
  rw [map_natCast, map_zero, ZMod.natCast_eq_zero_iff] at he
  have hppos : 0 < p - 1 := by
    have := (Fact.out : p.Prime).two_le
    omega
  exact absurd (Nat.le_of_dvd hppos he) (by omega)

private lemma exists_dworkRootFactor :
    ∃ w : 𝒪[CyclotomicField p ℚ_[p]],
      w ^ (p - 1) = -dworkCofactor p ∧ w - 1 ∈ 𝓂[CyclotomicField p ℚ_[p]] :=
  TauCeti.HenselianRing.exists_pow_eq_and_sub_one_mem_of_sub_one_mem
    (I := 𝓂[CyclotomicField p ℚ_[p]]) (J := 𝓂[CyclotomicField p ℚ_[p]]) le_rfl
    (isUnit_pred_integerRing p) (neg_dworkCofactor_sub_one_mem_maximalIdeal p)

private noncomputable def dworkRootFactor : 𝒪[CyclotomicField p ℚ_[p]] :=
  (exists_dworkRootFactor p).choose

private lemma dworkRootFactor_pow :
    dworkRootFactor p ^ (p - 1) = -dworkCofactor p :=
  (exists_dworkRootFactor p).choose_spec.1

private lemma dworkRootFactor_sub_one_mem :
    dworkRootFactor p - 1 ∈ 𝓂[CyclotomicField p ℚ_[p]] :=
  (exists_dworkRootFactor p).choose_spec.2

/-- Dwork's splitting element $\pi \in \mathcal{O}_{\mathbb{Q}_p(\zeta_p)}$ satisfying
$\pi^{p - 1} = -p$, $\pi$ a uniformizer, and $\zeta_p - (1 + \pi) \in (\pi)^2$.
For $p = 2$, $\pi = -2 = \zeta_2 - 1$; for odd $p$, $\pi = (\zeta_p - 1) w$ where
$w \equiv 1 \pmod{\mathfrak{m}}$ is the Hensel $(p - 1)$-st root of $-p / (1 - \zeta_p)^{p - 1}$. -/
noncomputable def dworkPi : 𝒪[CyclotomicField p ℚ_[p]] :=
  if p = 2 then -2 else (integerZetaP p - 1) * dworkRootFactor p

/-- At $p = 2$, Dwork's splitting element is `-2`. -/
@[simp]
theorem dworkPi_two : dworkPi 2 = -2 := by
  simp [dworkPi]

/-- Dwork's splitting equation $\pi^{p - 1} = -p$ in `𝒪[CyclotomicField p ℚ_[p]]`. -/
theorem dworkPi_pow_pred :
    dworkPi p ^ (p - 1) = -(p : 𝒪[CyclotomicField p ℚ_[p]]) := by
  by_cases hp2 : p = 2
  · subst hp2
    simp
  · rw [dworkPi, ite_eq_right (fun h ↦ absurd h hp2), mul_pow, dworkRootFactor_pow p]
    have hodd : Odd p := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp2
    have heven : Even (p - 1) := by
      obtain ⟨k, rfl⟩ := hodd
      exact ⟨k, by omega⟩
    have hswap : (integerZetaP p - 1) ^ (p - 1) = (1 - integerZetaP p) ^ (p - 1) := by
      rw [show integerZetaP p - 1 = -(1 - integerZetaP p) by ring, heven.neg_pow]
    rw [hswap, mul_neg, one_sub_integerZetaP_pow_mul_dworkCofactor]

/-- Dwork's splitting equation $\pi^{p - 1} = -p$ in `CyclotomicField p ℚ_[p]`. -/
theorem coe_dworkPi_pow_pred :
    ((dworkPi p : 𝒪[CyclotomicField p ℚ_[p]]) : CyclotomicField p ℚ_[p]) ^ (p - 1) =
      -(p : CyclotomicField p ℚ_[p]) := by
  have h := congrArg (fun x : 𝒪[CyclotomicField p ℚ_[p]] ↦
    (x : CyclotomicField p ℚ_[p])) (dworkPi_pow_pred p)
  push_cast at h
  exact h

/-- Dwork's splitting element `dworkPi p` is irreducible in `𝒪[CyclotomicField p ℚ_[p]]`,
hence a uniformizer of `CyclotomicField p ℚ_[p]`. -/
theorem dworkPi_irreducible : Irreducible (dworkPi p) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [dworkPi_two]
    have h2 : (1 - integerZetaP 2 : 𝒪[CyclotomicField 2 ℚ_[2]]) = 2 := by
      apply Subtype.ext
      rw [show (2 : 𝒪[CyclotomicField 2 ℚ_[2]]) = 1 + 1 by norm_num]
      simp [coe_integerZetaP, zetaP_two]
    have hirr2 : Irreducible (2 : 𝒪[CyclotomicField 2 ℚ_[2]]) := by
      rw [← h2]
      exact irreducible_one_sub_integerZetaP 2
    exact Associated.irreducible ⟨-1, by simp⟩ hirr2
  · rw [dworkPi, ite_eq_right (fun h ↦ absurd h hp2)]
    have hw_unit : IsUnit (dworkRootFactor p) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      have hsub : IsLocalRing.residue 𝒪[CyclotomicField p ℚ_[p]]
          (dworkRootFactor p - 1) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).2 (dworkRootFactor_sub_one_mem p)
      rw [map_sub, map_one, sub_eq_zero] at hsub
      rw [hsub]
      exact one_ne_zero
    rw [mul_comm]
    exact (irreducible_isUnit_mul hw_unit).mpr (irreducible_integerZetaP_sub_one p)

/-- Congruence $\zeta_p \equiv 1 + \pi \pmod{\pi^2}$ in `𝒪[CyclotomicField p ℚ_[p]]`. -/
theorem zetaP_sub_one_sub_dworkPi_mem_sq :
    integerZetaP p - (1 + dworkPi p) ∈ Ideal.span {dworkPi p} ^ 2 := by
  by_cases hp2 : p = 2
  · subst hp2
    have h0 : integerZetaP 2 - (1 + dworkPi 2) = 0 := by
      apply Subtype.ext
      rw [dworkPi_two, show (2 : 𝒪[CyclotomicField 2 ℚ_[2]]) = 1 + 1 by norm_num]
      simp [coe_integerZetaP, zetaP_two]
    rw [h0]
    exact Submodule.zero_mem _
  · rw [← (dworkPi_irreducible p).maximalIdeal_eq, dworkPi,
      ite_eq_right (fun h ↦ absurd h hp2)]
    have hfac : integerZetaP p - (1 + (integerZetaP p - 1) * dworkRootFactor p) =
        (integerZetaP p - 1) * (1 - dworkRootFactor p) := by ring
    rw [hfac, pow_two]
    have hmem1 : integerZetaP p - 1 ∈ 𝓂[CyclotomicField p ℚ_[p]] :=
      (IsLocalRing.mem_maximalIdeal _).2 (irreducible_integerZetaP_sub_one p).not_isUnit
    have hmem2 : 1 - dworkRootFactor p ∈ 𝓂[CyclotomicField p ℚ_[p]] := by
      rw [show (1 - dworkRootFactor p : 𝒪[CyclotomicField p ℚ_[p]]) =
        -(dworkRootFactor p - 1) by ring]
      exact Submodule.neg_mem _ (dworkRootFactor_sub_one_mem p)
    exact Ideal.mul_mem_mul hmem1 hmem2

/-- The normalized `ℚ≥0`-valued absolute value of `dworkPi p` in `CyclotomicField p ℚ_[p]` is
$p^{-1}$. -/
@[simp]
theorem normalizedAbsoluteValue_dworkPi :
    TauCeti.normalizedAbsoluteValue (CyclotomicField p ℚ_[p])
        (dworkPi p : CyclotomicField p ℚ_[p]) = (p : ℚ≥0)⁻¹ := by
  rw [TauCeti.normalizedAbsoluteValue_irreducible (dworkPi_irreducible p),
    natCard_residueField_cyclotomic_ratPadic p]

/-- Under `TauCeti.normalizedNormedField (CyclotomicField p ℚ_[p])`, the norm of `dworkPi p`
equals $p^{-1}$. -/
theorem norm_dworkPi :
    let _ := TauCeti.normalizedNormedField (CyclotomicField p ℚ_[p])
    ‖((dworkPi p : 𝒪[CyclotomicField p ℚ_[p]]) : CyclotomicField p ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  intro nrm
  have hnorm := TauCeti.normalizedNormedField_norm_def
    ((dworkPi p : 𝒪[CyclotomicField p ℚ_[p]]) : CyclotomicField p ℚ_[p])
  rw [hnorm, normalizedAbsoluteValue_dworkPi p]
  simp

/-- Under `TauCeti.algebraicExtensionNormedField ℚ_[p] (CyclotomicField p ℚ_[p])` (extending
the standard $p$-adic norm on `ℚ_[p]`), `‖dworkPi p‖ ^ (p - 1) = p⁻¹`. -/
theorem algebraicExtension_norm_dworkPi_pow_pred :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (CyclotomicField p ℚ_[p])
    ‖((dworkPi p : 𝒪[CyclotomicField p ℚ_[p]]) : CyclotomicField p ℚ_[p])‖ ^ (p - 1) =
      (p : ℝ)⁻¹ := by
  intro nrm
  have halg := TauCeti.algebraicExtensionNormedField_norm_algebraMap
    (K := ℚ_[p]) (M := CyclotomicField p ℚ_[p]) (p : ℚ_[p])
  rw [← norm_pow, coe_dworkPi_pow_pred p, norm_neg,
    show (p : CyclotomicField p ℚ_[p]) =
      algebraMap ℚ_[p] (CyclotomicField p ℚ_[p]) (p : ℚ_[p]) by simp,
    halg]
  have hpad := congrArg NNReal.toReal (_root_.Padic.normalizedAbsoluteValue_eq_nnnorm p (p : ℚ_[p]))
  rw [coe_nnNorm, Padic.norm_p] at hpad
  exact_mod_cast hpad

/-- Under `TauCeti.algebraicExtensionNormedField ℚ_[p] (CyclotomicField p ℚ_[p])` (extending
the standard $p$-adic norm on `ℚ_[p]`), `‖dworkPi p‖ = p ^ (-1 / (p - 1))`. -/
theorem algebraicExtension_norm_dworkPi :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (CyclotomicField p ℚ_[p])
    ‖((dworkPi p : 𝒪[CyclotomicField p ℚ_[p]]) : CyclotomicField p ℚ_[p])‖ =
      (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := by
  intro nrm
  have hp1 : (1 : ℕ) ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    linarith
  have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hp_eq := algebraicExtension_norm_dworkPi_pow_pred p
  dsimp only at hp_eq
  have hpow := congrArg (fun x : ℝ ↦ x ^ ((1 : ℝ) / ((p : ℝ) - 1))) hp_eq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_sub hp1, Nat.cast_one,
    mul_one_div_cancel hp_sub_pos.ne', Real.rpow_one, Real.inv_rpow hp_nonneg,
    ← Real.rpow_neg hp_nonneg, ← neg_div] at hpow
  exact hpow

/-- Bundled specification of Dwork's splitting element `dworkPi p`:
$\pi^{p - 1} = -p$, $\pi$ is irreducible in $\mathcal{O}_K$, $\zeta_p - (1 + \pi) \in (\pi)^2$,
and $|\pi|_K = p^{-1}$. -/
theorem dworkPi_spec :
    dworkPi p ^ (p - 1) = -(p : 𝒪[CyclotomicField p ℚ_[p]]) ∧
      Irreducible (dworkPi p) ∧
      integerZetaP p - (1 + dworkPi p) ∈ Ideal.span {dworkPi p} ^ 2 ∧
      TauCeti.normalizedAbsoluteValue (CyclotomicField p ℚ_[p])
        (dworkPi p : CyclotomicField p ℚ_[p]) = (p : ℚ≥0)⁻¹ :=
  ⟨dworkPi_pow_pred p, dworkPi_irreducible p, zetaP_sub_one_sub_dworkPi_mem_sq p,
    normalizedAbsoluteValue_dworkPi p⟩

end DworkElement

/-! ### 3. Dwork's non-commutative binomial congruence and ultrametric bounds -/

section NonCommutativeBinomial

private def dworkPowRem {R : Type*} [Ring R] (π α β : R) : ℕ → R
  | 0 => 0
  | n + 1 => α ^ n * β + dworkPowRem π α β n * α + π * dworkPowRem π α β n * β

private lemma pow_add_mul_eq_pow_add_mul_dworkPowRem {R : Type*} [Ring R] {π : R}
    (hπc : ∀ x : R, π * x = x * π) (α β : R) :
    ∀ n : ℕ, (α + π * β) ^ n = α ^ n + π * dworkPowRem π α β n
  | 0 => by simp [dworkPowRem]
  | n + 1 => by
    have ih := pow_add_mul_eq_pow_add_mul_dworkPowRem hπc α β n
    set q := dworkPowRem π α β n
    have hc1 : α ^ n * (π * β) = π * (α ^ n * β) := by
      rw [← mul_assoc, ← hπc (α ^ n), mul_assoc]
    have hc2 : π * q * (π * β) = π * (π * q * β) := by
      rw [← mul_assoc (π * q), mul_assoc π q π, ← hπc q, mul_assoc π (π * q) β]
    have hmul : (α ^ n + π * q) * (α + π * β) =
        α ^ (n + 1) + π * (α ^ n * β + q * α + π * q * β) := by
      simp only [add_mul, mul_add, pow_succ]
      rw [hc1, hc2]
      simp only [mul_assoc]
      abel
    rw [pow_succ, ih, hmul]
    rfl

private def dworkBinomRem {R : Type*} [Ring R] (p : ℕ) (π α β : R) : R :=
  dworkPowRem π α β p - β -
    ∑ k ∈ Finset.Ico 2 p, ((p.choose k / p : ℕ) : R) * π ^ (k - 2) * (α + π * β) ^ k

private lemma dwork_binom_eq {R : Type*} [Ring R] {p : ℕ} [Fact p.Prime] {π : R}
    (hπc : ∀ x : R, π * x = x * π) (hπ : π ^ (p - 1) = -(p : R)) (α β : R) :
    (1 + π * α + π ^ 2 * β) ^ p =
      1 + π ^ p * (α ^ p - α) + π ^ (p + 1) * dworkBinomRem p π α β := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p := by omega
  set x : R := π * (α + π * β)
  have hx_eq : 1 + π * α + π ^ 2 * β = 1 + x := by
    simp only [x, pow_two, mul_add, mul_assoc, add_assoc]
  have hcomm_x : Commute (1 : R) x := Commute.one_left x
  have hcomm_π : Commute π (α + π * β) := hπc (α + π * β)
  have hπ_pow_comm : ∀ (m : ℕ) (y : R), π ^ m * y = y * π ^ m := by
    intro m y
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hπc y, mul_assoc]
  have hp_cast : (p : R) = -π ^ (p - 1) := by rw [hπ, neg_neg]
  have hexp : (1 + x) ^ p = ∑ k ∈ Finset.range (p + 1), x ^ k * (p.choose k : R) := by
    rw [add_comm (1 : R) x, hcomm_x.symm.add_pow p]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [one_pow, mul_one]
  have hsplit : ∑ k ∈ Finset.range (p + 1), x ^ k * (p.choose k : R) =
      1 + x * (p : R) + (∑ k ∈ Finset.Ico 2 p, x ^ k * (p.choose k : R)) + x ^ p := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos,
      Finset.sum_eq_sum_Ico_succ_bot hp2]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
      Nat.choose_one_right]
    abel
  have hterm1 : x * (p : R) = -(π ^ p * α) - π ^ (p + 1) * β := by
    rw [hp_cast, mul_neg, ← hπ_pow_comm (p - 1) x]
    have hxp : π ^ (p - 1) * x = π ^ p * (α + π * β) := by
      rw [show x = π * (α + π * β) from rfl, ← mul_assoc, ← pow_succ,
        Nat.sub_add_cancel hp1]
    rw [hxp, mul_add, ← mul_assoc, ← pow_succ]
    abel
  have hterm_p : x ^ p = π ^ p * α ^ p + π ^ (p + 1) * dworkPowRem π α β p := by
    rw [hcomm_π.mul_pow, pow_add_mul_eq_pow_add_mul_dworkPowRem hπc α β p, mul_add,
      ← mul_assoc, ← pow_succ]
  have hterm_mid : ∑ k ∈ Finset.Ico 2 p, x ^ k * (p.choose k : R) =
      -(π ^ (p + 1) * ∑ k ∈ Finset.Ico 2 p,
        ((p.choose k / p : ℕ) : R) * π ^ (k - 2) * (α + π * β) ^ k) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : 2 ≤ k := (Finset.mem_Ico.1 hk).1
    have hk_lt : k < p := (Finset.mem_Ico.1 hk).2
    have hdvd : p ∣ p.choose k := hp.dvd_choose_self (by omega) hk_lt
    have hch : (p.choose k : R) = (p : R) * ((p.choose k / p : ℕ) : R) := by
      have hmul : p.choose k = p * (p.choose k / p) := (Nat.mul_div_cancel' hdvd).symm
      nth_rw 1 [hmul]
      rw [Nat.cast_mul]
    rw [hcomm_π.mul_pow, hch, hp_cast]
    have hexp_k : p - 1 + k = p + 1 + (k - 2) := by omega
    calc π ^ k * (α + π * β) ^ k * (-π ^ (p - 1) * ((p.choose k / p : ℕ) : R))
        = -(π ^ k * ((α + π * β) ^ k * (π ^ (p - 1) * ((p.choose k / p : ℕ) : R)))) := by
            simp only [neg_mul, mul_neg, mul_assoc]
      _ = -(π ^ k * ((π ^ (p - 1) * (α + π * β) ^ k) * ((p.choose k / p : ℕ) : R))) := by
            rw [← mul_assoc ((α + π * β) ^ k), hπ_pow_comm (p - 1) ((α + π * β) ^ k),
              mul_assoc]
      _ = -(π ^ k * π ^ (p - 1) * (((p.choose k / p : ℕ) : R) * (α + π * β) ^ k)) := by
            rw [← mul_assoc (π ^ k), (Nat.cast_commute (p.choose k / p) ((α + π * β) ^ k)).eq]
            simp only [mul_assoc]
      _ = -(π ^ (p + 1) * (((p.choose k / p : ℕ) : R) * π ^ (k - 2) * (α + π * β) ^ k)) := by
            rw [← pow_add, add_comm k (p - 1), hexp_k, pow_add, mul_assoc,
              ← mul_assoc (π ^ (k - 2)),
              (Nat.cast_commute (p.choose k / p) (π ^ (k - 2))).eq, mul_assoc]
  rw [hx_eq, hexp, hsplit, hterm1, hterm_p, hterm_mid]
  rw [dworkBinomRem, mul_sub, mul_sub, mul_sub]
  abel

/-- **Dwork's non-commutative binomial congruence.** Over any associative ring $R$ and prime $p$,
if $\pi \in R$ is central and satisfies $\pi^{p - 1} = -p$, then for all $\alpha, \beta \in R$,
$(1 + \pi \alpha + \pi^2 \beta)^p \equiv 1 + \pi^p (\alpha^p - \alpha) \pmod{\pi^{p + 1} R}$. -/
theorem dwork_binom_congr {R : Type*} [Ring R] {p : ℕ} [Fact p.Prime] {π : R}
    (hπc : ∀ x : R, π * x = x * π) (hπ : π ^ (p - 1) = -(p : R)) (α β : R) :
    ∃ r : R, (1 + π * α + π ^ 2 * β) ^ p = 1 + π ^ p * (α ^ p - α) + π ^ (p + 1) * r :=
  ⟨dworkBinomRem p π α β, dwork_binom_eq hπc hπ α β⟩

/-- Specialization of `DworkSplitting.dwork_binom_congr` to any associative
`𝒪[CyclotomicField p ℚ_[p]]`-algebra $R$, with $\pi$ the image of `DworkSplitting.dworkPi p`. -/
theorem dwork_binom_congr_algebra {R : Type*} [Ring R] {p : ℕ} [Fact p.Prime]
    [Algebra 𝒪[CyclotomicField p ℚ_[p]] R] (α β : R) :
    let π : R := algebraMap 𝒪[CyclotomicField p ℚ_[p]] R (dworkPi p)
    ∃ r : R, (1 + π * α + π ^ 2 * β) ^ p = 1 + π ^ p * (α ^ p - α) + π ^ (p + 1) * r := by
  intro π
  refine dwork_binom_congr (fun x ↦ Algebra.commutes _ x) ?_ α β
  rw [← map_pow, dworkPi_pow_pred p, map_neg, map_natCast]

private lemma norm_mul_le_one {R : Type*} [SeminormedRing R] {a b : R}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 :=
  (norm_mul_le a b).trans ((mul_le_mul ha hb (norm_nonneg b) zero_le_one).trans_eq (one_mul 1))

private lemma norm_sub_le_max_ultra {R : Type*} [SeminormedAddCommGroup R] [IsUltrametricDist R]
    (a b : R) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

private lemma norm_dworkPowRem_le_one {R : Type*} [SeminormedRing R] [IsUltrametricDist R]
    {π α β : R} (hπ : ‖π‖ ≤ 1) (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    ∀ n : ℕ, ‖dworkPowRem π α β n‖ ≤ 1
  | 0 => by simp [dworkPowRem]
  | n + 1 => by
    have ih := norm_dworkPowRem_le_one hπ hα hβ n
    have h1 : ‖α ^ n * β‖ ≤ 1 := by
      cases n with
      | zero => simpa using hβ
      | succ m =>
        have hap : ‖α ^ (m + 1)‖ ≤ 1 :=
          (norm_pow_le' α m.succ_pos).trans (pow_le_one₀ (norm_nonneg _) hα)
        exact norm_mul_le_one hap hβ
    have h2 : ‖dworkPowRem π α β n * α‖ ≤ 1 := norm_mul_le_one ih hα
    have h3 : ‖π * dworkPowRem π α β n * β‖ ≤ 1 :=
      norm_mul_le_one (norm_mul_le_one hπ ih) hβ
    rw [dworkPowRem]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)

private lemma norm_dworkBinomRem_le_one {R : Type*} [SeminormedRing R] [IsUltrametricDist R]
    (p : ℕ) {π α β : R} (hπ : ‖π‖ ≤ 1) (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    ‖dworkBinomRem p π α β‖ ≤ 1 := by
  have hq := norm_dworkPowRem_le_one hπ hα hβ p
  have hsum_in : ‖α + π * β‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hα (norm_mul_le_one hπ hβ))
  have hsum : ‖∑ k ∈ Finset.Ico 2 p,
      ((p.choose k / p : ℕ) : R) * π ^ (k - 2) * (α + π * β) ^ k‖ ≤ 1 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Ico.1 hk).1
    have hpow_in : ‖(α + π * β) ^ k‖ ≤ 1 :=
      (norm_pow_le' _ (by omega)).trans (pow_le_one₀ (norm_nonneg _) hsum_in)
    have hterm : ‖π ^ (k - 2) * (α + π * β) ^ k‖ ≤ 1 := by
      rcases eq_or_lt_of_le hk2 with rfl | hk_gt
      · simpa using hpow_in
      · have hpk : ‖π ^ (k - 2)‖ ≤ 1 :=
          (norm_pow_le' π (by omega)).trans (pow_le_one₀ (norm_nonneg _) hπ)
        exact norm_mul_le_one hpk hpow_in
    rw [mul_assoc, ← nsmul_eq_mul]
    exact (IsUltrametricDist.norm_nsmul_le _ _).trans hterm
  rw [dworkBinomRem]
  exact (norm_sub_le_max_ultra _ _).trans
    (max_le ((norm_sub_le_max_ultra _ _).trans (max_le hq hβ)) hsum)

/-- **Ultrametric norm bound for Dwork's binomial congruence.** Over any ultrametric seminormed
ring $R$ and prime $p$, if $\pi \in R$ is central with $\pi^{p - 1} = -p$ and $\|\pi\| \le 1$, then
for all $\alpha, \beta \in R$ with $\|\alpha\| \le 1$ and $\|\beta\| \le 1$,
$\|(1 + \pi \alpha + \pi^2 \beta)^p - (1 + \pi^p (\alpha^p - \alpha))\| \le \|\pi\|^{p + 1}$. -/
theorem norm_dwork_binom_sub_le {R : Type*} [SeminormedRing R] [IsUltrametricDist R]
    {p : ℕ} [Fact p.Prime] {π : R} (hπc : ∀ x : R, π * x = x * π)
    (hπ : π ^ (p - 1) = -(p : R)) (hπnorm : ‖π‖ ≤ 1) {α β : R} (hα : ‖α‖ ≤ 1)
    (hβ : ‖β‖ ≤ 1) :
    ‖(1 + π * α + π ^ 2 * β) ^ p - (1 + π ^ p * (α ^ p - α))‖ ≤ ‖π‖ ^ (p + 1) := by
  have heq := dwork_binom_eq hπc hπ α β
  rw [show (1 + π * α + π ^ 2 * β) ^ p - (1 + π ^ p * (α ^ p - α)) =
      π ^ (p + 1) * dworkBinomRem p π α β by rw [heq]; abel]
  calc ‖π ^ (p + 1) * dworkBinomRem p π α β‖
      ≤ ‖π ^ (p + 1)‖ * ‖dworkBinomRem p π α β‖ := norm_mul_le _ _
    _ ≤ ‖π‖ ^ (p + 1) * 1 := mul_le_mul (norm_pow_le' π (Nat.succ_pos p))
        (norm_dworkBinomRem_le_one p hπnorm hα hβ) (norm_nonneg _) (by positivity)
    _ = ‖π‖ ^ (p + 1) := mul_one _

/-- Specialization of `DworkSplitting.norm_dwork_binom_sub_le` to `CyclotomicField p ℚ_[p]` equipped
with `TauCeti.normalizedNormedField`. -/
theorem norm_dwork_binom_sub_le_cyclotomic (p : ℕ) [Fact p.Prime]
    {α β : CyclotomicField p ℚ_[p]}
    (hα : let _ := TauCeti.normalizedNormedField (CyclotomicField p ℚ_[p]); ‖α‖ ≤ 1)
    (hβ : let _ := TauCeti.normalizedNormedField (CyclotomicField p ℚ_[p]); ‖β‖ ≤ 1) :
    let _ := TauCeti.normalizedNormedField (CyclotomicField p ℚ_[p])
    let π : CyclotomicField p ℚ_[p] := dworkPi p
    ‖(1 + π * α + π ^ 2 * β) ^ p - (1 + π ^ p * (α ^ p - α))‖ ≤ ‖π‖ ^ (p + 1) := by
  intro nrm π
  have := TauCeti.normalizedNormedField_isUltrametricDist (CyclotomicField p ℚ_[p])
  have hπnorm : ‖(dworkPi p : CyclotomicField p ℚ_[p])‖ ≤ 1 := by
    have hnd := norm_dworkPi p
    dsimp only at hnd
    rw [hnd]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  exact norm_dwork_binom_sub_le (fun x ↦ mul_comm _ x) (coe_dworkPi_pow_pred p) hπnorm hα hβ

/-- Specialization of `DworkSplitting.norm_dwork_binom_sub_le` to `CyclotomicField p ℚ_[p]` equipped
with `TauCeti.algebraicExtensionNormedField ℚ_[p] (CyclotomicField p ℚ_[p])`. -/
theorem algebraicExtension_norm_dwork_binom_sub_le_cyclotomic (p : ℕ) [Fact p.Prime]
    {α β : CyclotomicField p ℚ_[p]}
    (hα : let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (CyclotomicField p ℚ_[p]);
      ‖α‖ ≤ 1)
    (hβ : let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (CyclotomicField p ℚ_[p]);
      ‖β‖ ≤ 1) :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (CyclotomicField p ℚ_[p])
    let π : CyclotomicField p ℚ_[p] := dworkPi p
    ‖(1 + π * α + π ^ 2 * β) ^ p - (1 + π ^ p * (α ^ p - α))‖ ≤ ‖π‖ ^ (p + 1) := by
  intro nrm π
  have := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] (CyclotomicField p ℚ_[p])
  have hπnorm : ‖(dworkPi p : CyclotomicField p ℚ_[p])‖ ≤ 1 := by
    have hnd := algebraicExtension_norm_dworkPi p
    dsimp only at hnd
    rw [hnd]
    refine Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) ?_
    have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      linarith
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hp_sub_pos.le
  exact norm_dwork_binom_sub_le (fun x ↦ mul_comm _ x) (coe_dworkPi_pow_pred p) hπnorm hα hβ

/-- Specialization of `DworkSplitting.norm_dwork_binom_sub_le` to any ultrametric normed
`CyclotomicField p ℚ_[p]`-algebra $R$ with `‖1‖ = 1` (for the spectral norm on
`CyclotomicField p ℚ_[p]`). -/
theorem norm_dwork_binom_sub_le_normedAlgebra {R : Type*} [NormedRing R] [NormOneClass R]
    [IsUltrametricDist R] {p : ℕ} [Fact p.Prime] [Algebra (CyclotomicField p ℚ_[p]) R]
    (hsmul : let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (CyclotomicField p ℚ_[p]);
      ∀ (r : CyclotomicField p ℚ_[p]) (x : R), ‖r • x‖ ≤ ‖r‖ * ‖x‖)
    {α β : R} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    let π : R := algebraMap (CyclotomicField p ℚ_[p]) R (dworkPi p)
    ‖(1 + π * α + π ^ 2 * β) ^ p - (1 + π ^ p * (α ^ p - α))‖ ≤ ‖π‖ ^ (p + 1) := by
  intro π
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (CyclotomicField p ℚ_[p])
  have hπnorm : ‖algebraMap (CyclotomicField p ℚ_[p]) R (dworkPi p : CyclotomicField p ℚ_[p])‖ ≤
      1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    refine (hsmul _ _).trans ?_
    rw [norm_one, mul_one]
    have hnd := algebraicExtension_norm_dworkPi p
    dsimp only at hnd
    rw [hnd]
    refine Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) ?_
    have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      linarith
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hp_sub_pos.le
  refine norm_dwork_binom_sub_le (fun x ↦ Algebra.commutes _ x) ?_ hπnorm hα hβ
  rw [← map_pow, coe_dworkPi_pow_pred p, map_neg, map_natCast]

end NonCommutativeBinomial

/-! ### 4. Concrete non-commutative matrix witnesses (`p = 3` and `p = 2`) -/

section MatrixWitnesses

private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => a
    | ⟨0, _⟩, ⟨1, _⟩ => b
    | ⟨1, _⟩, ⟨0, _⟩ => c
    | ⟨1, _⟩, ⟨1, _⟩ => d

@[simp] private lemma mat2_00 {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := rfl

@[simp] private lemma mat2_01 {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := rfl

@[simp] private lemma mat2_10 {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := rfl

@[simp] private lemma mat2_11 {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := rfl

private lemma mat2_mul {R : Type*} [CommRing R] (a b c d e f g h : R) :
    mat2 a b c d * mat2 e f g h =
      mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_sub {R : Type*} [Ring R] (a b c d e f g h : R) :
    mat2 a b c d - mat2 e f g h = mat2 (a - e) (b - f) (c - g) (d - h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Concrete non-commuting $2 \times 2$ matrix witness over `𝒪[CyclotomicField 3 ℚ_[3]]`
verifying Dwork's binomial congruence at $p = 3$ with $\alpha \beta \ne \beta \alpha$ and
$\alpha^3 - \alpha \ne 0$. -/
theorem dwork_binom_matrix_witness_three :
    let R := Matrix (Fin 2) (Fin 2) 𝒪[CyclotomicField 3 ℚ_[3]]
    let π : R := algebraMap 𝒪[CyclotomicField 3 ℚ_[3]] R (dworkPi 3)
    let α : R := Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 1
    let β : R := Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 0
    α * β ≠ β * α ∧
      α ^ 3 - α ≠ 0 ∧
      ∃ r : R, (1 + π * α + π ^ 2 * β) ^ 3 = 1 + π ^ 3 * (α ^ 3 - α) + π ^ 4 * r := by
  intro R π α β
  have hα : α = mat2 0 1 1 1 := rfl
  have hβ : β = mat2 1 0 0 0 := rfl
  have hnc : α * β ≠ β * α := by
    intro h
    have h01 := congrArg (fun M : R ↦ M 0 1) h
    have hm1 : α * β = mat2 0 0 1 0 := by rw [hα, hβ, mat2_mul]; simp
    have hm2 : β * α = mat2 0 1 0 0 := by rw [hα, hβ, mat2_mul]; simp
    rw [hm1, hm2] at h01
    simp at h01
  have hpow3 : α ^ 3 - α ≠ 0 := by
    intro h
    have h00 : (α ^ 3 - α) 0 0 = 0 := congrArg (fun M : R ↦ M 0 0) h
    have ha3 : α ^ 3 = mat2 1 2 2 3 := by
      rw [pow_succ, pow_two, hα, mat2_mul]
      simp only [zero_mul, one_mul, zero_add]
      rw [mat2_mul]
      norm_num
    rw [ha3, hα, mat2_sub] at h00
    simp at h00
  exact ⟨hnc, hpow3, dwork_binom_congr_algebra (p := 3) α β⟩

/-- Sharpness witness at $p = 3$: for the non-commuting matrices $\alpha, \beta \in
\mathrm{M}_2(\mathcal{O}_{\mathbb{Q}_3(\zeta_3)})$ from `dwork_binom_matrix_witness_three`,
$(1 + \pi \alpha + \pi^2 \beta)^3$ is **not** congruent to $1 + \pi^3 (\alpha^2 - \alpha)$
modulo $\pi^4$, demonstrating that $\alpha^p$ (not $\alpha^2$) is essential. -/
theorem dwork_binom_matrix_not_sq_witness_three :
    let R := Matrix (Fin 2) (Fin 2) 𝒪[CyclotomicField 3 ℚ_[3]]
    let π : R := algebraMap 𝒪[CyclotomicField 3 ℚ_[3]] R (dworkPi 3)
    let α : R := Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 1
    let β : R := Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 0
    ¬ ∃ r : R, (1 + π * α + π ^ 2 * β) ^ 3 = 1 + π ^ 3 * (α ^ 2 - α) + π ^ 4 * r := by
  intro R π α β ⟨r, hr⟩
  have hα : α = mat2 0 1 1 1 := rfl
  obtain ⟨r₀, hr₀⟩ := dwork_binom_congr_algebra (p := 3) α β
  have hdiff : π ^ 3 * (α ^ 3 - α ^ 2) = π ^ 4 * (r - r₀) := by
    have hsub := congrArg (fun M : R ↦ M - (1 + π ^ 3 * (α ^ 2 - α) + π ^ 4 * r₀)) hr
    rw [hr₀] at hsub
    calc π ^ 3 * (α ^ 3 - α ^ 2)
        = (1 + π ^ 3 * (α ^ 3 - α) + π ^ 4 * r₀) -
            (1 + π ^ 3 * (α ^ 2 - α) + π ^ 4 * r₀) := by
            simp only [mul_sub]
            abel
      _ = (1 + π ^ 3 * (α ^ 2 - α) + π ^ 4 * r) -
            (1 + π ^ 3 * (α ^ 2 - α) + π ^ 4 * r₀) := hsub
      _ = π ^ 4 * (r - r₀) := by
            simp only [mul_sub]
            abel
  have h01 := congrArg (fun M : R ↦ M 0 1) hdiff
  have ha32 : α ^ 3 - α ^ 2 = mat2 0 1 1 1 := by
    have ha2 : α ^ 2 = mat2 1 1 1 2 := by
      rw [pow_two, hα, mat2_mul]
      norm_num
    have ha3 : α ^ 3 = mat2 1 2 2 3 := by
      rw [pow_succ, ha2, hα, mat2_mul]
      norm_num
    rw [ha3, ha2, mat2_sub]
    norm_num
  have hπ_entry (n : ℕ) (M : R) :
      (π ^ n * M) 0 1 = dworkPi 3 ^ n * M 0 1 := by
    have hπs : π = dworkPi 3 • (1 : R) := Algebra.algebraMap_eq_smul_one _
    rw [hπs, smul_pow, one_pow, Algebra.smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  rw [hπ_entry 3, hπ_entry 4, ha32, mat2_01, mul_one, show (4 : ℕ) = 3 + 1 by rfl,
    pow_succ _ 3] at h01
  have hmul : dworkPi 3 ^ 3 * 1 = dworkPi 3 ^ 3 * (dworkPi 3 * (r - r₀) 0 1) := by
    simpa [mul_assoc, mul_one] using h01
  have hcancel : (1 : 𝒪[CyclotomicField 3 ℚ_[3]]) = dworkPi 3 * (r - r₀) 0 1 :=
    mul_left_cancel₀ (pow_ne_zero 3 (dworkPi_irreducible 3).ne_zero) hmul
  have hunit : IsUnit (dworkPi 3) :=
    ⟨⟨dworkPi 3, (r - r₀) 0 1, hcancel.symm, by rw [mul_comm]; exact hcancel.symm⟩, rfl⟩
  exact (dworkPi_irreducible 3).not_isUnit hunit

/-- Concrete non-commuting $2 \times 2$ matrix witness over `𝒪[CyclotomicField 2 ℚ_[2]]`
verifying Dwork's binomial congruence at $p = 2$ with $\alpha \beta \ne \beta \alpha$ and
$\alpha^2 - \alpha \ne 0$. -/
theorem dwork_binom_matrix_witness_two :
    let R := Matrix (Fin 2) (Fin 2) 𝒪[CyclotomicField 2 ℚ_[2]]
    let π : R := algebraMap 𝒪[CyclotomicField 2 ℚ_[2]] R (dworkPi 2)
    let α : R := Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 1
    let β : R := Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 0
    α * β ≠ β * α ∧
      α ^ 2 - α ≠ 0 ∧
      ∃ r : R, (1 + π * α + π ^ 2 * β) ^ 2 = 1 + π ^ 2 * (α ^ 2 - α) + π ^ 3 * r := by
  intro R π α β
  have hα : α = mat2 0 1 1 1 := rfl
  have hβ : β = mat2 1 0 0 0 := rfl
  have hnc : α * β ≠ β * α := by
    intro h
    have h01 := congrArg (fun M : R ↦ M 0 1) h
    have hm1 : α * β = mat2 0 0 1 0 := by rw [hα, hβ, mat2_mul]; simp
    have hm2 : β * α = mat2 0 1 0 0 := by rw [hα, hβ, mat2_mul]; simp
    rw [hm1, hm2] at h01
    simp at h01
  have hpow2 : α ^ 2 - α ≠ 0 := by
    intro h
    have h00 : (α ^ 2 - α) 0 0 = 0 := congrArg (fun M : R ↦ M 0 0) h
    have ha2 : α ^ 2 = mat2 1 1 1 2 := by
      rw [pow_two, hα, mat2_mul]
      norm_num
    rw [ha2, hα, mat2_sub] at h00
    simp at h00
  exact ⟨hnc, hpow2, dwork_binom_congr_algebra (p := 2) α β⟩

end MatrixWitnesses

end DworkSplitting
