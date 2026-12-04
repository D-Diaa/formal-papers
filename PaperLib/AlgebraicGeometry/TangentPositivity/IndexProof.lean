module
public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.Anticanonical
public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.PolarizedModel
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
import PaperLib.AlgebraicGeometry.LineBundle.SectionRing.OpenImmersion
import PaperLib.AlgebraicGeometry.TangentPositivity.CurveIndex
import PaperLib.AlgebraicGeometry.TangentPositivity.HilbertIndex
import PaperLib.AlgebraicGeometry.TangentPositivity.LinearSectionBound
import PaperLib.AlgebraicGeometry.TangentPositivity.ProjectiveCanonical
import PaperLib.AlgebraicGeometry.TangentPositivity.SerreVanishing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PolynomialQuotient
import TauCeti.RingTheory.MvPolynomial.Finrank
import all PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace

/-!
# Proof of the Kobayashi–Ochiai Fano-Index Characterization

This module completes the pure-proof under standard Lean axioms of the Kobayashi–Ochiai Fano-index
characterization
(`AlgebraicGeometry.kobayashi_ochiai_fano_index_of_ge_one`): for a smooth projective variety $X$
of dimension $n \ge 1$ over an algebraically closed field $K$ of characteristic zero and an ample
invertible sheaf $\mathcal{L}$ on $X$:
- if $-K_X \ge (n + 1)[\mathcal{L}]$, then $(X, \mathcal{L}) \cong
  (\mathbb{P}^n_K, \mathcal{O}_{\mathbb{P}^n_K}(1))$;
- if $-K_X \equiv n[\mathcal{L}]$, then $(X, \mathcal{L}) \cong (Q_n, \mathcal{O}_{Q_n}(1))$ for
  a smooth degree-$2$ projective hyperquadric $Q_n \subset \mathbb{P}^{n+1}_K$.

For $n = 1$, this delegates to `AlgebraicGeometry.kobayashi_ochiai_fano_index_one`. For $n \ge 2$,
the Hilbert-polynomial formulas (`HilbertIndex`) and linear-section codimension bound
(`LinearSectionBound`) identify the graded section ring $R(X, \mathcal{L})$ with
$K[X_0, \dots, X_n]$ when $d = L^n = 1$ and with $K[X_0, \dots, X_{n+1}]/(q)$ for an irreducible
quadric $q$ when $d = 2$. The ample open immersion
$X \hookrightarrow \mathrm{Proj}\,R(X, \mathcal{L})$ is then a proper open immersion into an
integral projective scheme, hence a $K$-isomorphism matching the tautological twisting sheaf via
`InvertibleSheaf.toProjectiveSpace`.

## Main declarations

- `AlgebraicGeometry.kobayashi_ochiai_fano_index_of_ge_one`: complete proof in Lean with standard
  axioms of both
  branches of Kobayashi–Ochiai for all $n \ge 1$.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

noncomputable section

local notation3 "botHomIdeal" K:arg k:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))

section PolynomialHelpers

private lemma finrank_mvPoly_hom (K : Type u) [Field K] (k d : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K d) =
      Nat.choose (d + k) k := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
  have h : k + 1 + d - 1 = d + k := by omega
  rw [h, Nat.choose_symm_add]

private lemma eq_C_of_hom_zero {K : Type u} [Field K] {k : ℕ}
    {p : MvPolynomial (Fin (k + 1)) K} (hp : p.IsHomogeneous 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp [MvPolynomial.coeff_C]
  · have hsum : m.sum (fun _ e ↦ e) ≠ 0 := by
      intro h0
      apply hm
      ext i
      have hle : m i ≤ m.sum (fun _ e ↦ e) := by
        by_cases hi : i ∈ m.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    have hcoeff : p.coeff m = 0 := by
      by_contra hne
      have hw : m.sum (fun _ e ↦ e) = 0 := by
        simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using hp hne
      exact hsum hw
    simp only [hcoeff, MvPolynomial.coeff_C, Ne.symm hm, ↓reduceIte]

private lemma decompose_mul_eq_sum {K : Type u} [Field K] {k : ℕ}
    [∀ i (x : MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K i), Decidable (x ≠ 0)]
    (a b : MvPolynomial (Fin (k + 1)) K) (m : ℕ) :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K
    (DirectSum.decompose 𝒜 (a * b) m : MvPolynomial (Fin (k + 1)) K) =
      ∑ i ∈ (DirectSum.decompose 𝒜 a).support,
        ∑ j ∈ (DirectSum.decompose 𝒜 b).support,
          if i + j = m then
            (DirectSum.decompose 𝒜 a i : MvPolynomial (Fin (k + 1)) K) *
              (DirectSum.decompose 𝒜 b j : MvPolynomial (Fin (k + 1)) K)
          else 0 := by
  intro 𝒜
  have hab : a * b =
      ∑ i ∈ (DirectSum.decompose 𝒜 a).support,
        ∑ j ∈ (DirectSum.decompose 𝒜 b).support,
          (DirectSum.decompose 𝒜 a i : MvPolynomial (Fin (k + 1)) K) *
            (DirectSum.decompose 𝒜 b j : MvPolynomial (Fin (k + 1)) K) := by
    conv_lhs =>
      rw [← DirectSum.sum_support_decompose 𝒜 a, ← DirectSum.sum_support_decompose 𝒜 b,
        Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  conv_lhs => rw [hab, DirectSum.decompose_sum]
  rw [DirectSum.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmem : (DirectSum.decompose 𝒜 a i : MvPolynomial (Fin (k + 1)) K) *
      (DirectSum.decompose 𝒜 b j : MvPolynomial (Fin (k + 1)) K) ∈ 𝒜 (i + j) :=
    SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a i).2 (DirectSum.decompose 𝒜 b j).2
  by_cases h : i + j = m
  · subst h
    simp only [↓reduceIte, DirectSum.decompose_of_mem_same 𝒜 hmem]
  · simp only [h, ↓reduceIte, DirectSum.decompose_of_mem_ne 𝒜 hmem h]

private lemma homogeneous_factors_of_mul_homogeneous {K : Type u} [Field K] {k d : ℕ}
    {a b : MvPolynomial (Fin (k + 1)) K} (hab : (a * b).IsHomogeneous d)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ∃ da db : ℕ, da + db = d ∧ a.IsHomogeneous da ∧ b.IsHomogeneous db := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K
  let sa := (DirectSum.decompose 𝒜 a).support
  let sb := (DirectSum.decompose 𝒜 b).support
  have hsa : sa.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply ha0
    rw [← DirectSum.sum_support_decompose 𝒜 a]
    change ∑ i ∈ sa, _ = 0
    rw [h, Finset.sum_empty]
  have hsb : sb.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hb0
    rw [← DirectSum.sum_support_decompose 𝒜 b]
    change ∑ i ∈ sb, _ = 0
    rw [h, Finset.sum_empty]
  let dmin_a := sa.min' hsa
  let dmax_a := sa.max' hsa
  let dmin_b := sb.min' hsb
  let dmax_b := sb.max' hsb
  have hmin_ne : (DirectSum.decompose 𝒜 (a * b) (dmin_a + dmin_b) :
      MvPolynomial (Fin (k + 1)) K) ≠ 0 := by
    rw [decompose_mul_eq_sum a b (dmin_a + dmin_b), Finset.sum_eq_single dmin_a]
    · rw [Finset.sum_eq_single dmin_b]
      · simp only [↓reduceIte]
        have ha_ne : (DirectSum.decompose 𝒜 a dmin_a : MvPolynomial (Fin (k + 1)) K) ≠ 0 := by
          intro h0
          exact (DFinsupp.mem_support_toFun _ _).mp (sa.min'_mem hsa) (Subtype.ext h0)
        have hb_ne : (DirectSum.decompose 𝒜 b dmin_b : MvPolynomial (Fin (k + 1)) K) ≠ 0 := by
          intro h0
          exact (DFinsupp.mem_support_toFun _ _).mp (sb.min'_mem hsb) (Subtype.ext h0)
        exact mul_ne_zero ha_ne hb_ne
      · intro j hj hjb
        have hle : dmin_b ≤ j := sb.min'_le j hj
        have hne : dmin_a + j ≠ dmin_a + dmin_b := by omega
        simp only [hne, ↓reduceIte]
      · intro h; exact absurd (sb.min'_mem hsb) h
    · intro i hi hia
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hli : dmin_a ≤ i := sa.min'_le i hi
      have hlj : dmin_b ≤ j := sb.min'_le j hj
      have hne : i + j ≠ dmin_a + dmin_b := by omega
      simp only [hne, ↓reduceIte]
    · intro h; exact absurd (sa.min'_mem hsa) h
  have hmax_ne : (DirectSum.decompose 𝒜 (a * b) (dmax_a + dmax_b) :
      MvPolynomial (Fin (k + 1)) K) ≠ 0 := by
    rw [decompose_mul_eq_sum a b (dmax_a + dmax_b), Finset.sum_eq_single dmax_a]
    · rw [Finset.sum_eq_single dmax_b]
      · simp only [↓reduceIte]
        have ha_ne : (DirectSum.decompose 𝒜 a dmax_a : MvPolynomial (Fin (k + 1)) K) ≠ 0 := by
          intro h0
          exact (DFinsupp.mem_support_toFun _ _).mp (sa.max'_mem hsa) (Subtype.ext h0)
        have hb_ne : (DirectSum.decompose 𝒜 b dmax_b : MvPolynomial (Fin (k + 1)) K) ≠ 0 := by
          intro h0
          exact (DFinsupp.mem_support_toFun _ _).mp (sb.max'_mem hsb) (Subtype.ext h0)
        exact mul_ne_zero ha_ne hb_ne
      · intro j hj hjb
        have hle : j ≤ dmax_b := sb.le_max' j hj
        have hne : dmax_a + j ≠ dmax_a + dmax_b := by omega
        simp only [hne, ↓reduceIte]
      · intro h; exact absurd (sb.max'_mem hsb) h
    · intro i hi hia
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hli : i ≤ dmax_a := sa.le_max' i hi
      have hlj : j ≤ dmax_b := sb.le_max' j hj
      have hne : i + j ≠ dmax_a + dmax_b := by omega
      simp only [hne, ↓reduceIte]
    · intro h; exact absurd (sa.max'_mem hsa) h
  have hab_mem : a * b ∈ 𝒜 d := (MvPolynomial.mem_homogeneousSubmodule d _).mpr hab
  have hmin_eq : dmin_a + dmin_b = d := by
    by_contra hne
    exact hmin_ne (DirectSum.decompose_of_mem_ne 𝒜 hab_mem (Ne.symm hne))
  have hmax_eq : dmax_a + dmax_b = d := by
    by_contra hne
    exact hmax_ne (DirectSum.decompose_of_mem_ne 𝒜 hab_mem (Ne.symm hne))
  have hle_a : dmin_a ≤ dmax_a := sa.min'_le dmax_a (sa.max'_mem hsa)
  have hle_b : dmin_b ≤ dmax_b := sb.min'_le dmax_b (sb.max'_mem hsb)
  have heq_a : dmin_a = dmax_a := by omega
  have heq_b : dmin_b = dmax_b := by omega
  refine ⟨dmin_a, dmin_b, hmin_eq, ?_, ?_⟩
  · have ha_eq : a = (DirectSum.decompose 𝒜 a dmin_a : MvPolynomial (Fin (k + 1)) K) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
      rw [Finset.sum_eq_single dmin_a]
      · intro i hi hne
        have h1 : dmin_a ≤ i := sa.min'_le i hi
        have h2 : i ≤ dmax_a := sa.le_max' i hi
        omega
      · intro h; exact absurd (sa.min'_mem hsa) h
    rw [ha_eq]
    exact (MvPolynomial.mem_homogeneousSubmodule dmin_a _).mp (DirectSum.decompose 𝒜 a dmin_a).2
  · have hb_eq : b = (DirectSum.decompose 𝒜 b dmin_b : MvPolynomial (Fin (k + 1)) K) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 b]
      rw [Finset.sum_eq_single dmin_b]
      · intro j hj hne
        have h1 : dmin_b ≤ j := sb.min'_le j hj
        have h2 : j ≤ dmax_b := sb.le_max' j hj
        omega
      · intro h; exact absurd (sb.min'_mem hsb) h
    rw [hb_eq]
    exact (MvPolynomial.mem_homogeneousSubmodule dmin_b _).mp (DirectSum.decompose 𝒜 b dmin_b).2

private lemma irreducible_of_mem_prime_deg_two {K : Type u} [Field K] {k : ℕ}
    {I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K)}
    (hI_prime : I.toIdeal.IsPrime)
    (hI1 : ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K 1, p ∈ I.toIdeal → p = 0)
    {q : MvPolynomial (Fin (k + 1)) K}
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K 2)
    (hq0 : q ≠ 0) (hqI : q ∈ I.toIdeal) : Irreducible q := by
  refine ⟨fun hu ↦ hI_prime.ne_top (Ideal.eq_top_of_isUnit_mem I.toIdeal hqI hu), fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hq0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hq0 (by rw [hab, h, mul_zero])
  have hab_hom : (a * b).IsHomogeneous 2 :=
    hab ▸ (MvPolynomial.mem_homogeneousSubmodule 2 q).mp hq
  obtain ⟨da, db, hdab, ha_hom, hb_hom⟩ := homogeneous_factors_of_mul_homogeneous hab_hom ha0 hb0
  by_cases hda : da = 0
  · left
    subst hda
    have haC := eq_C_of_hom_zero ha_hom
    have hc0 : a.coeff 0 ≠ 0 := fun h ↦ ha0 (by rw [haC, h, map_zero])
    rw [haC]
    exact (IsUnit.mk0 (a.coeff 0) hc0).map MvPolynomial.C
  · by_cases hdb : db = 0
    · right
      subst hdb
      have hbC := eq_C_of_hom_zero hb_hom
      have hc0 : b.coeff 0 ≠ 0 := fun h ↦ hb0 (by rw [hbC, h, map_zero])
      rw [hbC]
      exact (IsUnit.mk0 (b.coeff 0) hc0).map MvPolynomial.C
    · have hda1 : da = 1 := by omega
      have hdb1 : db = 1 := by omega
      subst hda1; subst hdb1
      rcases hI_prime.mem_or_mem (hab ▸ hqI) with haI | hbI
      · exact absurd (hI1 a ((MvPolynomial.mem_homogeneousSubmodule 1 a).mpr ha_hom) haI) ha0
      · exact absurd (hI1 b ((MvPolynomial.mem_homogeneousSubmodule 1 b).mpr hb_hom) hbI) hb0

private lemma mem_span_quadric_hom_iff {K : Type u} [Field K] {k t : ℕ}
    {q : MvPolynomial (Fin (k + 1)) K}
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K 2)
    {p : MvPolynomial (Fin (k + 1)) K}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K t)
    (hmem : p ∈ Ideal.span {q}) :
    (t < 2 → p = 0) ∧
      (2 ≤ t → ∃ g ∈ MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K (t - 2), p = q * g) := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K
  obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hmem
  have hdec : (DirectSum.decompose 𝒜 (q * h) t : MvPolynomial (Fin (k + 1)) K) = q * h :=
    DirectSum.decompose_of_mem_same 𝒜 hp
  have hsum : (DirectSum.decompose 𝒜 (q * h) t : MvPolynomial (Fin (k + 1)) K) =
      ∑ j ∈ (DirectSum.decompose 𝒜 h).support,
        if 2 + j = t then
          q * (DirectSum.decompose 𝒜 h j : MvPolynomial (Fin (k + 1)) K)
        else 0 := by
    rw [decompose_mul_eq_sum q h t]
    by_cases hq0 : q = 0
    · subst hq0
      simp only [DirectSum.decompose_zero, DFinsupp.support_zero, Finset.sum_empty, zero_mul,
        ite_self, Finset.sum_const_zero]
    · have hsq : (DirectSum.decompose 𝒜 q).support = {2} := by
        ext i
        simp only [DFinsupp.mem_support_toFun, Finset.mem_singleton]
        constructor
        · intro hi
          by_contra hne
          exact hi (Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 hq (Ne.symm hne)))
        · rintro rfl h0
          exact hq0 (by
            have h1 := congrArg Subtype.val h0
            rwa [DirectSum.decompose_of_mem_same 𝒜 hq] at h1)
      rw [hsq, Finset.sum_singleton]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [DirectSum.decompose_of_mem_same 𝒜 hq]
  constructor
  · intro ht
    rw [← hdec, hsum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : 2 + j ≠ t := by omega
    simp only [hne, ↓reduceIte]
  · intro ht
    refine ⟨(DirectSum.decompose 𝒜 h (t - 2) : MvPolynomial (Fin (k + 1)) K),
      (DirectSum.decompose 𝒜 h (t - 2)).2, ?_⟩
    rw [← hdec, hsum]
    by_cases hmem2 : t - 2 ∈ (DirectSum.decompose 𝒜 h).support
    · rw [Finset.sum_eq_single (t - 2)]
      · have heq : 2 + (t - 2) = t := by omega
        simp only [heq, ↓reduceIte]
      · intro j _ hne
        have hne' : 2 + j ≠ t := by omega
        simp only [hne', ↓reduceIte]
      · intro h'; exact absurd hmem2 h'
    · have h0 : DirectSum.decompose 𝒜 h (t - 2) = 0 := DFinsupp.notMem_support_iff.mp hmem2
      have h0' : (DirectSum.decompose 𝒜 h (t - 2) : MvPolynomial (Fin (k + 1)) K) = 0 :=
        congrArg Subtype.val h0
      rw [h0', mul_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : j ≠ t - 2 := fun heq ↦ hmem2 (heq ▸ hj)
      have hne' : 2 + j ≠ t := by omega
      simp only [hne', ↓reduceIte]

private lemma ringKrullDim_mvPoly_fin (K : Type u) [Field K] (k : ℕ) :
    ringKrullDim (MvPolynomial (Fin (k + 1)) K) = ((k + 1 : ℕ) : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]

private lemma ideal_height_le_of_ringKrullDim_quotient {K : Type u} [Field K] {k r : ℕ}
    (P : Ideal (MvPolynomial (Fin (k + 1)) K)) [P.IsPrime]
    (hdim : ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ P) = ((r + 1 : ℕ) : WithBot ℕ∞))
    (hr : r ≤ k) :
    P.height ≤ ((k - r : ℕ) : ℕ∞) := by
  have hadd := Ideal.height_add_ringKrullDim_quotient_of_finiteType K P
  rw [ringKrullDim_mvPoly_fin K k, hdim] at hadd
  cases hht : P.height with
  | top =>
    rw [hht] at hadd
    have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) + ((r + 1 : ℕ) : WithBot ℕ∞) =
        ((⊤ : ℕ∞) : WithBot ℕ∞) := by
      change (⊤ + ((r + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) = _
      simp
    rw [htop] at hadd
    exact absurd (WithBot.coe_injective hadd) (ENat.top_ne_natCast (k + 1))
  | coe m =>
    rw [hht] at hadd
    have hnat : m + (r + 1) = k + 1 := by
      have h1 : (((m + (r + 1) : ℕ) : ℕ∞) : WithBot ℕ∞) = (((k + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
        simpa [Nat.cast_add] using hadd
      exact_mod_cast WithBot.coe_injective h1
    exact_mod_cast (by omega : m ≤ k - r)

private lemma not_irrelevant_le_of_deg_one_eq_zero {K : Type u} [Field K] {k : ℕ}
    {I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K)}
    (hI1 : ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K 1, p ∈ I.toIdeal → p = 0) :
    ¬ HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) ≤ I := by
  intro hle
  have hX_mem : MvPolynomial.X (0 : Fin (k + 1)) ∈
      HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) := by
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    exact DirectSum.decompose_of_mem_ne (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K)
      ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K 0))
      (by omega)
  have hX0 : (MvPolynomial.X (0 : Fin (k + 1)) : MvPolynomial (Fin (k + 1)) K) = 0 :=
    hI1 _ ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K 0))
      (hle hX_mem)
  exact MvPolynomial.X_ne_zero 0 hX0

end PolynomialHelpers

section GradedSectionRingDim

variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

private lemma moduleFinite_globalSections_invertible
    [IsProper (X ↘ Spec (.of K))] (L : InvertibleSheaf X) (hL : L.IsAmple)
    (M : InvertibleSheaf X) : Module.Finite K Γ(M.obj, ⊤) := by
  have _ : IsNoetherian (Spec (.of K)) := inferInstance
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have _ : IsLocallyNoetherian X := inferInstance
  have _ : M.obj.IsQuasicoherent :=
    let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M.obj := M.property
    let F : _root_.SheafOfModules X.ringCatSheaf := M.obj
    inferInstanceAs F.IsQuasicoherent
  have _ : M.obj.IsFiniteType :=
    let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M.obj := M.property
    let F : _root_.SheafOfModules X.ringCatSheaf := M.obj
    inferInstanceAs F.IsFiniteType
  have _ : M.obj.IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType M.obj).mpr
      ⟨inferInstance, inferInstance⟩
  have _ : Module.Finite K (Scheme.Modules.Cohomology M.obj 0) :=
    serre_finiteness_of_isAmple (R := K) L hL M.obj 0
  exact Module.Finite.equiv (Scheme.Modules.cohomologyZeroBaseLinearEquiv K X M.obj)

private def evalPieceToNpow (L : InvertibleSheaf X) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤)) (t : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K t →ₗ[K] Γ((L.npow t).obj, ⊤) :=
  let e1 : Γ(L.gradedSymmetricAlgebra.obj.X t, ⊤) ≃ₗ[Γ(X, ⊤)]
      Γ((L.symmetricPower t).obj, ⊤) := L.gradedSectionRingComponentEquiv ⊤ t
  let e2 : Γ((L.symmetricPower t).obj, ⊤) ≃ₗ[Γ(X, ⊤)] Γ((L.npow t).obj, ⊤) :=
    Scheme.Modules.sectionsLinearEquiv
      ((SheafOfModules.isInvertible X).ι.mapIso (L.symmetricPowerIsoNpow t)) ⊤
  let e12 : Γ(L.gradedSymmetricAlgebra.obj.X t, ⊤) ≃ₗ[Γ(X, ⊤)] Γ((L.npow t).obj, ⊤) :=
    e1.trans e2
  { toFun := fun p ↦ e12 ((globalSectionRingEvalGradedHom K L s p.1) t)
    map_add' := fun p q ↦ by
      change e12 ((globalSectionRingEvalGradedHom K L s (p.1 + q.1)) t) = _
      rw [map_add, DirectSum.add_apply, map_add]
    map_smul' := fun c p ↦ by
      change e12 ((globalSectionRingEvalGradedHom K L s (c • p.1)) t) =
        c • e12 ((globalSectionRingEvalGradedHom K L s p.1) t)
      rw [MvPolynomial.smul_eq_C_mul, map_mul, globalSectionRingEvalGradedHom_C,
        ← Algebra.smul_def, DirectSum.smul_apply, map_smul,
        Scheme.Modules.base_smul_globalSections] }

private lemma evalPieceToNpow_eq_zero_iff (L : InvertibleSheaf X) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤)) (t : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K t) :
    evalPieceToNpow K L s t p = 0 ↔ globalSectionRingEvalGradedHom K L s p.1 = 0 := by
  let e12 := (L.gradedSectionRingComponentEquiv ⊤ t).trans (Scheme.Modules.sectionsLinearEquiv
    ((SheafOfModules.isInvertible X).ι.mapIso (L.symmetricPowerIsoNpow t)) ⊤)
  change e12 ((globalSectionRingEvalGradedHom K L s p.1) t) = 0 ↔ _
  rw [map_eq_zero_iff e12 e12.injective]
  have hmem : globalSectionRingEvalGradedHom K L s p.1 ∈ L.globalSectionRingGrading t :=
    (globalSectionRingEvalGradedHom K L s).map_mem p.2
  obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp hmem
  rw [← ha, DirectSum.of_eq_same (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, ⊤))]
  constructor
  · intro h; rw [h, map_zero]
  · intro h
    have h' := congrArg (fun z : L.globalSectionRing ↦ z t) h
    simpa only [DirectSum.of_eq_same (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, ⊤)),
      DirectSum.zero_apply] using h'

private lemma eval_surjective_of_forall_piece_surjective (L : InvertibleSheaf X) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤))
    (hsurj : ∀ t : ℕ, Function.Surjective (evalPieceToNpow K L s t)) :
    Function.Surjective (globalSectionRingEvalGradedHom K L s) := by
  classical
  intro y
  have hex : ∀ t ∈ (DirectSum.decompose L.globalSectionRingGrading y).support,
      ∃ p : MvPolynomial (Fin (k + 1)) K,
        globalSectionRingEvalGradedHom K L s p =
          (DirectSum.decompose L.globalSectionRingGrading y t : L.globalSectionRing) := by
    intro t _
    let e12 := (L.gradedSectionRingComponentEquiv ⊤ t).trans (Scheme.Modules.sectionsLinearEquiv
      ((SheafOfModules.isInvertible X).ι.mapIso (L.symmetricPowerIsoNpow t)) ⊤)
    let yt := DirectSum.decompose L.globalSectionRingGrading y t
    obtain ⟨p, hp⟩ := hsurj t (e12 (yt.1 t))
    refine ⟨p.1, ?_⟩
    have hcomp : (globalSectionRingEvalGradedHom K L s p.1) t = yt.1 t := e12.injective hp
    obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp
      ((globalSectionRingEvalGradedHom K L s).map_mem p.2)
    have ha' : DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) t a =
        globalSectionRingEvalGradedHom K L s p.1 := ha
    obtain ⟨b, hb⟩ := DirectSum.mem_summand.mp yt.2
    change globalSectionRingEvalGradedHom K L s p.1 = yt.1
    rw [← ha', ← hb] at hcomp ⊢
    rw [DirectSum.of_eq_same (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, ⊤)),
      DirectSum.of_eq_same (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, ⊤))] at hcomp
    rw [hcomp]
  choose f hf using fun t : (DirectSum.decompose L.globalSectionRingGrading y).support ↦
    hex t.1 t.2
  refine ⟨∑ t ∈ (DirectSum.decompose L.globalSectionRingGrading y).support.attach, f t, ?_⟩
  rw [map_sum]
  conv_rhs =>
    rw [← DirectSum.sum_support_decompose L.globalSectionRingGrading y, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun t _ ↦ hf t

private lemma finrank_globalSections_eq_npow_one (L : InvertibleSheaf X) :
    Module.finrank K Γ(L.obj, ⊤) = Module.finrank K Γ((L.npow 1).obj, ⊤) := by
  have hmk : LineBundleClass.mk L = LineBundleClass.mk (L.npow 1) := by
    rw [InvertibleSheaf.mk_npow, pow_one]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  let eΓ : Γ(L.obj, ⊤) ≃ₗ[K] Γ((L.npow 1).obj, ⊤) :=
    { toAddEquiv := (Scheme.Modules.sectionsLinearEquiv e ⊤).toAddEquiv
      map_smul' := fun c x ↦ by
        change (Scheme.Modules.sectionsLinearEquiv e ⊤) (c • x) =
          c • (Scheme.Modules.sectionsLinearEquiv e ⊤) x
        rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.base_smul_globalSections,
          LinearEquiv.map_smul] }
  exact eΓ.finrank_eq

end GradedSectionRingDim

section ProjIsomorphismMatching

variable (K : Type u) [Field K]

private def factorFromBotGradedHom (k : ℕ)
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K)) :
    (botHomIdeal K k).quotientGrading →+*ᵍ I.quotientGrading where
  toRingHom := Ideal.Quotient.factor (bot_le : (botHomIdeal K k).toIdeal ≤ I.toIdeal)
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr ⟨p, hp, rfl⟩

private lemma factorFromBotGradedHom_surjective (k : ℕ)
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K)) :
    Function.Surjective (factorFromBotGradedHom K k I) :=
  Ideal.Quotient.factor_surjective bot_le

private def projClosedImmersionOfHomIdeal (k : ℕ)
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K)) :
    Proj I.quotientGrading ⟶ projectiveSpace K k :=
  Proj.map (factorFromBotGradedHom K k I)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (factorFromBotGradedHom_surjective K k I))

private lemma projClosedImmersionOfHomIdeal_bot (k : ℕ) :
    projClosedImmersionOfHomIdeal K k (botHomIdeal K k) = 𝟙 (projectiveSpace K k) := by
  have hf : factorFromBotGradedHom K k (botHomIdeal K k) =
      GradedRingHom.id (botHomIdeal K k).quotientGrading := by
    apply GradedRingHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  dsimp only [projClosedImmersionOfHomIdeal]
  rw [Proj.map_congr hf _
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ Function.surjective_id)]
  exact Proj.map_id

private lemma awayι_congr_eq {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} (hfg : f = g) {d : ℕ} (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d)
    (hd : 0 < d) {B : CommRingCat.{u}} (α : CommRingCat.of (Away 𝒜 f) ⟶ B)
    (β : CommRingCat.of (Away 𝒜 g) ⟶ B)
    (hαβ : eqToHom (congrArg (fun x ↦ CommRingCat.of (Away 𝒜 x)) hfg) ≫ β = α) :
    Spec.map α ≫ Proj.awayι 𝒜 f hf hd = Spec.map β ≫ Proj.awayι 𝒜 g hg hd := by
  subst hfg; rw [eqToHom_refl, Category.id_comp] at hαβ; rw [← hαβ]

private lemma eqToHom_away_mk {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} (hfg : f = g) {d : ℕ} (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d)
    (m : ℕ) (x : A) (hx : x ∈ 𝒜 (m • d)) :
    eqToHom (congrArg (fun y ↦ CommRingCat.of (Away 𝒜 y)) hfg) (Away.mk 𝒜 hf m x hx) =
      Away.mk 𝒜 hg m x hx := by
  subst hfg; rfl

private lemma toSpecΓ_baseRingToStructurePresheaf {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (U : X.Opens) :
    U.toSpecΓ ≫ Spec.map ((X.baseRingToStructurePresheaf K).app (op U)) =
      U.ι ≫ (X ↘ Spec (.of K)) := by
  rw [Scheme.baseRingToStructurePresheaf_app, Spec.map_comp]
  change U.toSpecΓ ≫ Spec.map (X.presheaf.map (homOfLE le_top).op) ≫ _ = _
  rw [Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc]
  have hnat : X.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (Scheme.Modules.baseRingToGlobalSections K X)) =
      X ↘ Spec (.of K) := by
    have hbase : CommRingCat.ofHom (Scheme.Modules.baseRingToGlobalSections K X) =
        (Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop := by
      ext r
      rw [CommRingCat.hom_ofHom, CommRingCat.hom_comp, RingHom.comp_apply,
        Scheme.Modules.baseRingToGlobalSections_apply]
    rw [hbase, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  rw [hnat]

private lemma sectionProjChartImmersion_eq_toSpecΓ {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (h_aff : IsAffineOpen (L.obj.nonvanishingLocus s)) :
    L.sectionProjChartImmersion s h_aff =
      (L.obj.nonvanishingLocus s).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (L.sectionLocalizationRingEquiv s).toRingHom) ≫
        Proj.awayι L.globalSectionRingGrading (L.toGlobalDegreeOneSection s)
          (L.toGlobalDegreeOneSection_mem_grade_one s) Nat.one_pos := by
  have heq := (L.homogeneousNonvanishingLocus_toGlobalDegreeOneSection s).symm
  let U := L.obj.nonvanishingLocus s
  let V := L.homogeneousNonvanishingLocus 1 (L.toGlobalDegreeOneSection s)
  have hUV : U = V := heq
  rw [InvertibleSheaf.sectionProjChartImmersion_def,
    InvertibleSheaf.homogeneousProjChartImmersion_def,
    IsAffineOpen.isoSpec_hom, ← Category.assoc, ← Category.assoc]
  have h1 : (X.isoOfEq hUV).hom ≫ V.toSpecΓ =
      U.toSpecΓ ≫ Spec.map (X.presheaf.map (eqToHom hUV).op) := by
    have hle := Scheme.Opens.toSpecΓ_SpecMap_presheaf_map U V hUV.le
    have hhom : X.homOfLE hUV.le = (X.isoOfEq hUV).hom := by
      rw [← cancel_mono V.ι, Scheme.homOfLE_ι, Scheme.isoOfEq_hom_ι]
    rw [← hhom, ← hle]
    rfl
  rw [h1, Category.assoc, Category.assoc, ← Spec.map_comp_assoc]
  congr 2

private lemma gradedInverse_mem {A B : Type u} [CommRing A] [CommRing B]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R A] [Algebra S B]
    {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule S B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (F : 𝒜 →+*ᵍ ℬ) (eF : A ≃+* B)
    (heF : ∀ x, eF x = F x) {d : ℕ} {y : B} (hy : y ∈ ℬ d) :
    eF.symm y ∈ 𝒜 d := by
  classical
  let x := eF.symm y
  have hFx : F x = y := (heF x).symm.trans (eF.apply_symm_apply y)
  have hdec : DirectSum.decompose ℬ y =
      ∑ j ∈ (DirectSum.decompose 𝒜 x).support,
        DirectSum.of (fun n ↦ ℬ n) j ⟨F (DirectSum.decompose 𝒜 x j : A),
          F.map_mem (DirectSum.decompose 𝒜 x j).2⟩ := by
    conv_lhs =>
      rw [← hFx, ← DirectSum.sum_support_decompose 𝒜 x, map_sum, DirectSum.decompose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact DirectSum.decompose_of_mem ℬ (F.map_mem (DirectSum.decompose 𝒜 x j).2)
  have hzero_ne : ∀ j ∈ (DirectSum.decompose 𝒜 x).support, j ≠ d →
      (DirectSum.decompose 𝒜 x j : A) = 0 := by
    intro j hj hjd
    have hcomp : (DirectSum.decompose ℬ y j : B) = 0 :=
      DirectSum.decompose_of_mem_ne ℬ hy (Ne.symm hjd)
    rw [hdec, DirectSum.sum_apply, Finset.sum_eq_single j] at hcomp
    · rw [DirectSum.of_eq_same] at hcomp
      exact eF.injective (by rw [heF, map_zero]; exact hcomp)
    · intro i _ hij; rw [DirectSum.of_eq_of_ne (β := fun n ↦ ℬ n) _ _ _ (Ne.symm hij)]
    · intro h'; exact absurd hj h'
  have hx_eq : x = (DirectSum.decompose 𝒜 x d : A) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
    by_cases hd : d ∈ (DirectSum.decompose 𝒜 x).support
    · rw [Finset.sum_eq_single d]
      · intro j hj hjd; exact hzero_ne j hj hjd
      · intro h'; exact absurd hd h'
    · have h0 : DirectSum.decompose 𝒜 x d = 0 := DFinsupp.notMem_support_iff.mp hd
      have h0' : (DirectSum.decompose 𝒜 x d : A) = 0 := congrArg Subtype.val h0
      rw [h0']
      refine Finset.sum_eq_zero fun j hj ↦ hzero_ne j hj (fun h ↦ hd (h ▸ hj))
  change x ∈ 𝒜 d
  rw [hx_eq]
  exact (DirectSum.decompose 𝒜 x d).2

private lemma isOver_ampleOpenImmersion_comp_projMap
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (L : InvertibleSheaf X) (hL : L.IsAmple) {k : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
    (F : I.quotientGrading →+*ᵍ L.globalSectionRingGrading)
    (G : L.globalSectionRingGrading →+*ᵍ I.quotientGrading)
    (hFG : Function.RightInverse G F) (hGF : Function.LeftInverse G F)
    (hF_C : ∀ r : K, F (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C r)) =
      algebraMap Γ(X, ⊤) L.globalSectionRing (Scheme.Modules.baseRingToGlobalSections K X r)) :
    (L.ampleOpenImmersionToProj hL ≫ (Proj.mapIso F G hFG hGF).hom).IsOver (Spec (.of K)) := by
  have _ : CompactSpace X := (InvertibleSheaf.isAmple_iff.mp hL).compactSpace
  have _ : QuasiSeparatedSpace X := (InvertibleSheaf.isAmple_iff.mp hL).quasiSeparatedSpace
  let hF_irr : HomogeneousIdeal.irrelevant L.globalSectionRingGrading ≤
      (HomogeneousIdeal.irrelevant I.quotientGrading).map F :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective F hFG.surjective
  constructor
  let Idx := { dt : Σ _ : ℕ, L.globalSectionRing //
    0 < dt.1 ∧ dt.2 ∈ L.globalSectionRingGrading dt.1 ∧
      IsAffineOpen (L.homogeneousNonvanishingLocus dt.1 dt.2) }
  have hcov : (⨆ idx : Idx, L.homogeneousNonvanishingLocus idx.1.1 idx.1.2) = ⊤ := by
    refine top_unique fun x _ ↦ Opens.mem_iSup.mpr ?_
    obtain ⟨d, hd, hsec⟩ := (InvertibleSheaf.isAmple_iff.mp hL).exists_pos_forall_mk_eq x
    let L_d : InvertibleSheaf X := ⟨L.gradedSymmetricAlgebra.obj.X d, inferInstance⟩
    have hmk : LineBundleClass.mk L_d = LineBundleClass.mk L ^ d :=
      (LineBundleClass.mk_eq_mk_iff.mpr ⟨eqToIso (L.gradedSymmetricAlgebra_obj_X d)⟩).trans
        (L.mk_symmetricPower d)
    obtain ⟨s₀, hxs₀, hs₀_aff⟩ := hsec L_d hmk
    let t : L.globalSectionRing :=
      DirectSum.of (fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, ⊤)) d s₀
    have ht_mem : t ∈ L.globalSectionRingGrading d :=
      L.gradedSymmetricAlgebra.obj.of_mem_gradedSectionsGrading d s₀
    have hUt : L.homogeneousNonvanishingLocus d t = L_d.obj.nonvanishingLocus s₀ := by
      rw [InvertibleSheaf.homogeneousNonvanishingLocus_def,
        DirectSum.of_eq_same (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, ⊤))]
    exact ⟨⟨⟨d, t⟩, hd, ht_mem, hUt.symm ▸ hs₀_aff⟩, hUt.symm ▸ hxs₀⟩
  refine Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover
      (fun idx : Idx ↦ L.homogeneousNonvanishingLocus idx.1.1 idx.1.2) hcov) _ _ fun idx ↦ ?_
  rcases idx with ⟨⟨d, t⟩, hd, ht, haff⟩
  dsimp only at hd ht haff
  let U := L.homogeneousNonvanishingLocus d t
  change U.ι ≫ (L.ampleOpenImmersionToProj hL ≫ (Proj.mapIso F G hFG hGF).hom) ≫
      (Proj I.quotientGrading ↘ Spec (.of K)) = U.ι ≫ (X ↘ Spec (.of K))
  rw [← Category.assoc U.ι, ← Category.assoc U.ι,
    L.ampleOpenImmersionToProj_comp_ι hL hd ht haff,
    InvertibleSheaf.homogeneousProjChartImmersion_def, IsAffineOpen.isoSpec_hom,
    HomogeneousIdeal.over_proj_quotientGrading]
  let u := G t
  have hu : u ∈ I.quotientGrading d := G.map_mem ht
  have hFu : F u = t := hFG t
  let α : CommRingCat.of (Away L.globalSectionRingGrading (F u)) ⟶ Γ(X, U) :=
    eqToHom (congrArg (fun y ↦ CommRingCat.of (Away L.globalSectionRingGrading y)) hFu) ≫
      CommRingCat.ofHom (L.homogeneousLocalizationAwayRingEquiv ht).toRingHom
  have h1 : Spec.map (CommRingCat.ofHom (L.homogeneousLocalizationAwayRingEquiv ht).toRingHom) ≫
      Proj.awayι L.globalSectionRingGrading t ht hd =
      Spec.map α ≫ Proj.awayι L.globalSectionRingGrading (F u) (F.map_mem hu) hd :=
    (awayι_congr_eq L.globalSectionRingGrading hFu (F.map_mem hu) ht hd α _ rfl).symm
  have hhom : (Proj.mapIso F G hFG hGF).hom = Proj.map F hF_irr := Proj.mapIso_hom F G hFG hGF
  rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc (Spec.map _), h1,
    Category.assoc, hhom, Proj.awayι_comp_map_assoc F hF_irr hd u hu,
    Proj.awayι_toSpecCoeff I.quotientGrading hu hd, ← Spec.map_comp, ← Spec.map_comp,
    ← toSpecΓ_baseRingToStructurePresheaf K U]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext r
  have halg_u : algebraMap K (Away I.quotientGrading u) r =
      Away.mk I.quotientGrading hu 0 (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C r))
        (by
          rw [zero_smul]
          exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
            (MvPolynomial.isHomogeneous_C _ r)) := by
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk]
    have hval : (algebraMap (I.quotientGrading 0) (Away I.quotientGrading u)
        (algebraMap K (I.quotientGrading 0) r)).val =
        Localization.mk (algebraMap K (MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal) r) 1 := by
      rw [HomogeneousLocalization.algebraMap_eq]
      change (HomogeneousLocalization.mk _).val = _
      rw [HomogeneousLocalization.val_mk, SetLike.GradeZero.coe_algebraMap]
      rfl
    exact hval.trans (congrArg _ (Subtype.ext (pow_zero u).symm))
  change L.homogeneousLocalizationAwayRingEquiv ht
      (eqToHom (congrArg (fun y ↦ CommRingCat.of (Away L.globalSectionRingGrading y)) hFu)
        (Away.map F u (algebraMap K (Away I.quotientGrading u) r))) =
    (X.baseRingToStructurePresheaf K).app (op U) r
  rw [halg_u, Away.map_mk,
    eqToHom_away_mk L.globalSectionRingGrading hFu (F.map_mem hu) ht 0,
    InvertibleSheaf.homogeneousLocalizationAwayRingEquiv_mk]
  symm
  refine L.eq_homogeneousSectionRatio_of_smul_pow_eq ht _ ?_
  rw [hF_C r, CommMon.restrictGradedSections_algebraMap, pow_zero, Algebra.algebraMap_eq_smul_one,
    Scheme.baseRingToStructurePresheaf_app]
  rfl

private lemma irrelevant_quotientGrading_ne_bot {k : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
    (hI_irr : ¬ HomogeneousIdeal.irrelevant
      (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) ≤ I) :
    HomogeneousIdeal.irrelevant I.quotientGrading ≠ ⊥ := by
  classical
  intro hbot
  apply hI_irr
  intro p hp
  have hmk_irr : Ideal.Quotient.mk I.toIdeal p ∈
      HomogeneousIdeal.irrelevant I.quotientGrading := by
    change p ∈ HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) at hp
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hp ⊢
    have hzero : (DirectSum.decompose I.quotientGrading
        (Ideal.Quotient.mk I.toIdeal p) 0 : MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal) =
        Ideal.Quotient.mk I.toIdeal (DirectSum.decompose
          (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) p 0 :
          MvPolynomial (Fin (k + 1)) K) := by
      have hdec : DirectSum.decompose I.quotientGrading (Ideal.Quotient.mk I.toIdeal p) =
          ∑ j ∈ (DirectSum.decompose
              (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) p).support,
            DirectSum.of (fun n ↦ I.quotientGrading n) j
              ⟨Ideal.Quotient.mk I.toIdeal (DirectSum.decompose
                  (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) p j : _),
                (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr
                  ⟨_, (DirectSum.decompose _ p j).2, rfl⟩⟩ := by
        conv_lhs =>
          rw [← DirectSum.sum_support_decompose
            (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) p, map_sum,
            DirectSum.decompose_sum]
        refine Finset.sum_congr rfl fun j _ ↦ DirectSum.decompose_of_mem I.quotientGrading
          ((TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr
            ⟨_, (DirectSum.decompose _ p j).2, rfl⟩)
      rw [hdec, DirectSum.sum_apply]
      by_cases h0 : 0 ∈ (DirectSum.decompose
          (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) p).support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj0
          rw [DirectSum.of_eq_of_ne (β := fun n ↦ I.quotientGrading n) _ _ _ (Ne.symm hj0)]
        · intro h'; exact absurd h0 h'
      · have hp0' : DirectSum.decompose
            (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) p 0 = 0 :=
          DFinsupp.notMem_support_iff.mp h0
        have hp0 : (DirectSum.decompose
            (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) p 0 :
            MvPolynomial (Fin (k + 1)) K) = 0 := congrArg Subtype.val hp0'
        rw [hp0, map_zero]
        change (∑ j ∈ _, _ : I.quotientGrading 0).1 = 0
        rw [Submodule.coe_sum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : j ≠ 0 := fun h ↦ h0 (h ▸ hj)
        rw [DirectSum.of_eq_of_ne (β := fun n ↦ I.quotientGrading n) _ _ _ (Ne.symm hne)]
        rfl
    rw [GradedRing.proj_apply] at hp ⊢
    rw [hzero, hp, map_zero]
  rw [hbot] at hmk_irr
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmk_irr

private lemma toProjectiveSpace_comp_ι_eq {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) {k : ℕ} (s : Fin (k + 1) → Γ(L.obj, ⊤))
    (hs : L.IsGeneratingSectionFamily s) (i : Fin (k + 1)) :
    (L.obj.nonvanishingLocus (s i)).ι ≫ L.toProjectiveSpace K s hs =
      (L.obj.nonvanishingLocus (s i)).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial K k i).toRingHom ≫
          CommRingCat.ofHom (L.projectiveSpaceChartHom K s i)) ≫
        Proj.awayι (botHomIdeal K k).quotientGrading
          (Ideal.Quotient.mk (botHomIdeal K k).toIdeal (MvPolynomial.X i))
          ((botHomIdeal K k).mk_X_mem_quotientGrading i) Nat.one_pos := by
  let U := L.obj.nonvanishingLocus (s i)
  let B := botHomIdeal K k
  have hres := L.resLE_toProjectiveSpace_comp_chartIsoSpec (R := K) s hs i
  have hci : ((projectiveSpaceChartIsoSpec K k i).inv ≫ projectiveSpaceChartι K k i :
      Spec (.of (MvPolynomial (Fin k) K)) ⟶ Proj B.quotientGrading) =
      Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial K k i).toRingHom) ≫
        Proj.awayι B.quotientGrading (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i))
          (B.mk_X_mem_quotientGrading i) Nat.one_pos := by
    change (Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial K k i).toRingHom) ≫
      (Proj.basicOpenIsoSpec B.quotientGrading _ (B.mk_X_mem_quotientGrading i)
        Nat.one_pos).inv) ≫ (Proj.basicOpen B.quotientGrading _).ι = _
    rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
  calc U.ι ≫ L.toProjectiveSpace K s hs
      = (L.toProjectiveSpace K s hs).resLE (projectiveSpaceBasicOpen K k i) U
          (L.toProjectiveSpace_preimage_basicOpen (R := K) s hs i).ge ≫
          (projectiveSpaceBasicOpen K k i).ι := (Scheme.Hom.resLE_comp_ι _ _).symm
    _ = ((L.toProjectiveSpace K s hs).resLE (projectiveSpaceBasicOpen K k i) U
          (L.toProjectiveSpace_preimage_basicOpen (R := K) s hs i).ge ≫
          (projectiveSpaceChartIsoSpec K k i).hom) ≫
          ((projectiveSpaceChartIsoSpec K k i).inv ≫ projectiveSpaceChartι K k i) := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, projectiveSpaceChartι_def]
    _ = U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom K s i)) ≫
          ((projectiveSpaceChartIsoSpec K k i).inv ≫ projectiveSpaceChartι K k i) := by
        rw [hres, Category.assoc]
    _ = _ := by
        change U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom K s i)) ≫
            ((projectiveSpaceChartIsoSpec K k i).inv ≫ projectiveSpaceChartι K k i :
              Spec (.of (MvPolynomial (Fin k) K)) ⟶ Proj B.quotientGrading) = _
        rw [hci, ← Spec.map_comp_assoc]

private lemma awayMap_comp_sectionLocalization_eq_chartHom
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) {k : ℕ} (s : Fin (k + 1) → Γ(L.obj, ⊤))
    (E : (botHomIdeal K k).quotientGrading →+*ᵍ L.globalSectionRingGrading)
    (hEX : ∀ m : Fin (k + 1),
      E (Ideal.Quotient.mk (botHomIdeal K k).toIdeal (MvPolynomial.X m)) =
        L.toGlobalDegreeOneSection (s m))
    (hEC : ∀ r : K,
      E (Ideal.Quotient.mk (botHomIdeal K k).toIdeal (MvPolynomial.C r)) =
        algebraMap Γ(X, ⊤) L.globalSectionRing (Scheme.Modules.baseRingToGlobalSections K X r))
    (i : Fin (k + 1)) :
    (CommRingCat.ofHom (Away.map E
        (Ideal.Quotient.mk (botHomIdeal K k).toIdeal (MvPolynomial.X i))) ≫
      eqToHom (congrArg (fun y ↦ CommRingCat.of (Away L.globalSectionRingGrading y)) (hEX i)) ≫
      CommRingCat.ofHom (L.sectionLocalizationRingEquiv (s i)).toRingHom :
      CommRingCat.of (Away (botHomIdeal K k).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal K k).toIdeal (MvPolynomial.X i))) ⟶
        Γ(X, L.obj.nonvanishingLocus (s i))) =
    CommRingCat.ofHom (chartAwayEquivMvPolynomial K k i).toRingHom ≫
      CommRingCat.ofHom (L.projectiveSpaceChartHom K s i) := by
  let U := L.obj.nonvanishingLocus (s i)
  let B := botHomIdeal K k
  let φ_l : CommRingCat.of (Away B.quotientGrading
      (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i))) ⟶ Γ(X, U) :=
    CommRingCat.ofHom (Away.map E (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i))) ≫
      eqToHom (congrArg (fun y ↦ CommRingCat.of (Away L.globalSectionRingGrading y)) (hEX i)) ≫
      CommRingCat.ofHom (L.sectionLocalizationRingEquiv (s i)).toRingHom
  have hring : φ_l.hom.comp (chartAwayEquivMvPolynomial K k i).symm.toRingHom =
      L.projectiveSpaceChartHom K s i := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
    · have hC_mem : Ideal.Quotient.mk B.toIdeal (MvPolynomial.C r) ∈
          B.quotientGrading (0 • 1) := by
        rw [zero_smul]
        exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (MvPolynomial.isHomogeneous_C _ r)
      have hsymm_r : (chartAwayEquivMvPolynomial K k i).symm (MvPolynomial.C r) =
          Away.mk B.quotientGrading (B.mk_X_mem_quotientGrading i) 0
            (Ideal.Quotient.mk B.toIdeal (MvPolynomial.C r)) hC_mem :=
        (chartAwayEquivMvPolynomial K k i).injective <| by
          rw [AlgEquiv.apply_symm_apply, chartAwayEquivMvPolynomial_mk]
          exact ((TauCeti.dehomogenize i).commutes r).symm
      change L.sectionLocalizationRingEquiv (s i)
          (eqToHom (congrArg (fun y ↦ CommRingCat.of (Away L.globalSectionRingGrading y)) (hEX i))
            (Away.map E _ ((chartAwayEquivMvPolynomial K k i).symm (MvPolynomial.C r)))) =
        L.projectiveSpaceChartHom K s i (MvPolynomial.C r)
      rw [hsymm_r, Away.map_mk,
        eqToHom_away_mk L.globalSectionRingGrading (hEX i)
          (E.map_mem (B.mk_X_mem_quotientGrading i))
          (L.toGlobalDegreeOneSection_mem_grade_one (s i)) 0,
        L.sectionLocalizationRingEquiv_mk (s i) 0, L.projectiveSpaceChartHom_C]
      symm
      refine L.eq_sectionPowerRatio_of_smul_pow_eq (s i) _ ?_
      rw [hEC r, CommMon.restrictGradedSections_algebraMap, pow_zero,
        Algebra.algebraMap_eq_smul_one, Scheme.baseRingToStructurePresheaf_app]
      rfl
    · have hX_mem : Ideal.Quotient.mk B.toIdeal (MvPolynomial.X (i.succAbove j)) ∈
          B.quotientGrading (1 • 1) := by
        simpa using B.mk_X_mem_quotientGrading (i.succAbove j)
      have hsymm_X : (chartAwayEquivMvPolynomial K k i).symm (MvPolynomial.X j) =
          Away.mk B.quotientGrading (B.mk_X_mem_quotientGrading i) 1
            (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X (i.succAbove j))) hX_mem :=
        (chartAwayEquivMvPolynomial K k i).injective <| by
          rw [AlgEquiv.apply_symm_apply, chartAwayEquivMvPolynomial_mk, TauCeti.dehomogenize_X,
            Fin.insertNth_apply_succAbove]
      change L.sectionLocalizationRingEquiv (s i)
          (eqToHom (congrArg (fun y ↦ CommRingCat.of (Away L.globalSectionRingGrading y)) (hEX i))
            (Away.map E _ ((chartAwayEquivMvPolynomial K k i).symm (MvPolynomial.X j)))) =
        L.projectiveSpaceChartHom K s i (MvPolynomial.X j)
      rw [hsymm_X, Away.map_mk,
        eqToHom_away_mk L.globalSectionRingGrading (hEX i)
          (E.map_mem (B.mk_X_mem_quotientGrading i))
          (L.toGlobalDegreeOneSection_mem_grade_one (s i)) 1,
        L.sectionLocalizationRingEquiv_mk (s i) 1, L.projectiveSpaceChartHom_X]
      symm
      refine L.eq_sectionPowerRatio_of_smul_pow_eq (s i) _ ?_
      rw [hEX (i.succAbove j), pow_one,
        InvertibleSheaf.toGlobalDegreeOneSection_apply,
        InvertibleSheaf.toGlobalDegreeOneSection_apply,
        L.restrictGradedSections_toDegreeOneSection U.leTop,
        L.restrictGradedSections_toDegreeOneSection U.leTop,
        ← L.sectionRatio_smul (s i) (s (i.succAbove j)) le_rfl, LinearMap.map_smul]
  apply CommRingCat.hom_ext
  ext z
  have hz := RingHom.congr_fun hring (chartAwayEquivMvPolynomial K k i z)
  change φ_l ((chartAwayEquivMvPolynomial K k i).symm (chartAwayEquivMvPolynomial K k i z)) =
    L.projectiveSpaceChartHom K s i (chartAwayEquivMvPolynomial K k i z) at hz
  rwa [AlgEquiv.symm_apply_apply] at hz

private lemma isIso_ampleOpenImmersion_comp_projMap
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) (hL : L.IsAmple) {k : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
    (F : I.quotientGrading →+*ᵍ L.globalSectionRingGrading)
    (G : L.globalSectionRingGrading →+*ᵍ I.quotientGrading)
    (hFG : Function.RightInverse G F) (hGF : Function.LeftInverse G F)
    (hf_over : (L.ampleOpenImmersionToProj hL ≫
      (Proj.mapIso F G hFG hGF).hom).IsOver (Spec (.of K)))
    (hI_prime : I.toIdeal.IsPrime)
    (hI_irr : ¬ HomogeneousIdeal.irrelevant
      (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) ≤ I) :
    IsIso (L.ampleOpenImmersionToProj hL ≫ (Proj.mapIso F G hFG hGF).hom) := by
  let f : X ⟶ Proj I.quotientGrading :=
    L.ampleOpenImmersionToProj hL ≫ (Proj.mapIso F G hFG hGF).hom
  have _ : IsSeparated (Proj I.quotientGrading ↘ Spec (.of K)) := inferInstance
  have hcomp_uc : UniversallyClosed (f ≫ (Proj I.quotientGrading ↘ Spec (.of K))) := by
    rw [hf_over.comp_over]; infer_instance
  have _ : UniversallyClosed f :=
    UniversallyClosed.of_comp_of_isSeparated f (Proj I.quotientGrading ↘ Spec (.of K))
  have _ : IsOpenImmersion f := inferInstance
  have _ : IsDomain (MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal) :=
    Ideal.Quotient.isDomain I.toIdeal
  have _ : IsIntegral (Proj I.quotientGrading) :=
    Proj.isIntegral_of_isDomain I.quotientGrading (irrelevant_quotientGrading_ne_bot K I hI_irr)
  have hclopen : IsClopen (Set.range f.base) :=
    ⟨f.isClosedMap.isClosed_range, f.isOpenEmbedding.isOpen_range⟩
  have hne : (Set.range f.base).Nonempty := Set.range_nonempty _
  have huniv : Set.range f.base = Set.univ :=
    (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
  exact isIso_of_isOpenImmersion_of_opensRange_eq_top f (Opens.ext huniv)

private lemma ampleOpenImmersion_comp_projMap_eq_toProjectiveSpace
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (L : InvertibleSheaf X) (hL : L.IsAmple) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤))
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
    (F : I.quotientGrading →+*ᵍ L.globalSectionRingGrading)
    (G : L.globalSectionRingGrading →+*ᵍ I.quotientGrading)
    (hFG : Function.RightInverse G F) (hGF : Function.LeftInverse G F)
    (hF_X : ∀ m : Fin (k + 1),
      F (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X m)) = L.toGlobalDegreeOneSection (s m))
    (hF_C : ∀ r : K, F (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C r)) =
      algebraMap Γ(X, ⊤) L.globalSectionRing (Scheme.Modules.baseRingToGlobalSections K X r))
    (hs : L.IsGeneratingSectionFamily s)
    (hpre_i : ∀ i : Fin (k + 1),
      (L.ampleOpenImmersionToProj hL ≫ (Proj.mapIso F G hFG hGF).hom) ⁻¹ᵁ
          Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) =
        L.obj.nonvanishingLocus (s i))
    [IsIso (L.ampleOpenImmersionToProj hL ≫ (Proj.mapIso F G hFG hGF).hom)] :
    (L.ampleOpenImmersionToProj hL ≫ (Proj.mapIso F G hFG hGF).hom) ≫
      projClosedImmersionOfHomIdeal K k I = L.toProjectiveSpace K s hs := by
  have _ : CompactSpace X := (InvertibleSheaf.isAmple_iff.mp hL).compactSpace
  have _ : QuasiSeparatedSpace X := (InvertibleSheaf.isAmple_iff.mp hL).quasiSeparatedSpace
  let f : X ⟶ Proj I.quotientGrading :=
    L.ampleOpenImmersionToProj hL ≫ (Proj.mapIso F G hFG hGF).hom
  let B := botHomIdeal K k
  let qI := factorFromBotGradedHom K k I
  let E : B.quotientGrading →+*ᵍ L.globalSectionRingGrading := F.comp qI
  have hE_surj : Function.Surjective E :=
    hFG.surjective.comp (factorFromBotGradedHom_surjective K k I)
  let hE_irr := HomogeneousIdeal.irrelevant_le_map_of_surjective E hE_surj
  have hEX (m : Fin (k + 1)) :
      E (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X m)) = L.toGlobalDegreeOneSection (s m) :=
    hF_X m
  have hEC (r : K) :
      E (Ideal.Quotient.mk B.toIdeal (MvPolynomial.C r)) =
        algebraMap Γ(X, ⊤) L.globalSectionRing (Scheme.Modules.baseRingToGlobalSections K X r) :=
    hF_C r
  have hcomp_proj : ((Proj.mapIso F G hFG hGF).hom ≫ projClosedImmersionOfHomIdeal K k I :
      Proj L.globalSectionRingGrading ⟶ Proj B.quotientGrading) = Proj.map E hE_irr := by
    rw [Proj.mapIso_hom F G hFG hGF]
    dsimp only [projClosedImmersionOfHomIdeal]
    rw [← Proj.map_comp]
  refine Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover (fun i ↦ L.obj.nonvanishingLocus (s i))
      (InvertibleSheaf.isGeneratingSectionFamily_iff.mp hs)) _ _ fun i ↦ ?_
  let U := L.obj.nonvanishingLocus (s i)
  have haff_U : IsAffineOpen U := by
    have hB_aff : IsAffineOpen (Proj.basicOpen I.quotientGrading
        (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))) :=
      Proj.isAffineOpen_basicOpen I.quotientGrading _ (I.mk_X_mem_quotientGrading i) Nat.one_pos
    dsimp only [U]
    rw [← hpre_i i]
    exact hB_aff.preimage f
  have hsec_ι :
      U.ι ≫ L.ampleOpenImmersionToProj hL = L.sectionProjChartImmersion (s i) haff_U := by
    rw [InvertibleSheaf.sectionProjChartImmersion_def,
      ← L.ampleOpenImmersionToProj_comp_ι hL Nat.one_pos
        (L.toGlobalDegreeOneSection_mem_grade_one (s i))
        ((L.homogeneousNonvanishingLocus_toGlobalDegreeOneSection (s i)).symm ▸ haff_U),
      ← Category.assoc, Scheme.isoOfEq_hom_ι]
  have hlhs : U.ι ≫ (f ≫ projClosedImmersionOfHomIdeal K k I) =
      U.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (Away.map E (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i))) ≫
          eqToHom (congrArg (fun y ↦ CommRingCat.of (Away L.globalSectionRingGrading y)) (hEX i)) ≫
          CommRingCat.ofHom (L.sectionLocalizationRingEquiv (s i)).toRingHom) ≫
        Proj.awayι B.quotientGrading (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i))
          (B.mk_X_mem_quotientGrading i) Nat.one_pos := by
    change U.ι ≫ L.ampleOpenImmersionToProj hL ≫
        ((Proj.mapIso F G hFG hGF).hom ≫ projClosedImmersionOfHomIdeal K k I :
          Proj L.globalSectionRingGrading ⟶ Proj B.quotientGrading) = _
    rw [hcomp_proj, ← Category.assoc U.ι,
      hsec_ι, sectionProjChartImmersion_eq_toSpecΓ L (s i) haff_U, Category.assoc, Category.assoc]
    let β : CommRingCat.of (Away L.globalSectionRingGrading
          (E (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i)))) ⟶ Γ(X, U) :=
      eqToHom (congrArg (fun y ↦ CommRingCat.of (Away L.globalSectionRingGrading y)) (hEX i)) ≫
        CommRingCat.ofHom (L.sectionLocalizationRingEquiv (s i)).toRingHom
    have hsw : Spec.map (CommRingCat.ofHom (L.sectionLocalizationRingEquiv (s i)).toRingHom) ≫
        Proj.awayι L.globalSectionRingGrading (L.toGlobalDegreeOneSection (s i))
          (L.toGlobalDegreeOneSection_mem_grade_one (s i)) Nat.one_pos =
        Spec.map β ≫ Proj.awayι L.globalSectionRingGrading
          (E (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i)))
          (E.map_mem (B.mk_X_mem_quotientGrading i)) Nat.one_pos :=
      (awayι_congr_eq L.globalSectionRingGrading (hEX i)
        (E.map_mem (B.mk_X_mem_quotientGrading i))
        (L.toGlobalDegreeOneSection_mem_grade_one (s i)) Nat.one_pos β _ rfl).symm
    rw [← Category.assoc (Spec.map _), hsw, Category.assoc,
      Proj.awayι_comp_map E hE_irr Nat.one_pos _ (B.mk_X_mem_quotientGrading i),
      ← Spec.map_comp_assoc]
  change U.ι ≫ (f ≫ projClosedImmersionOfHomIdeal K k I) = U.ι ≫ L.toProjectiveSpace K s hs
  rw [hlhs, toProjectiveSpace_comp_ι_eq K L s hs i,
    awayMap_comp_sectionLocalization_eq_chartHom K L s E hEX hEC i]

private lemma exists_iso_proj_of_bijective_eval
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) (hL : L.IsAmple) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤))
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
    (hI_eq : I.toIdeal = (globalSectionRingKer K L s).toIdeal)
    (hI_prime : I.toIdeal.IsPrime)
    (hI_irr : ¬ HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K) ≤ I)
    (hsurj : Function.Surjective (globalSectionRingEvalGradedHom K L s)) :
    ∃ (e : X ≅ Proj I.quotientGrading),
      e.hom.IsOver (Spec (.of K)) ∧
      ∃ (hs : L.IsGeneratingSectionFamily s),
        e.hom ≫ projClosedImmersionOfHomIdeal K k I = L.toProjectiveSpace K s hs := by
  let ev := globalSectionRingEvalGradedHom K L s
  let F : I.quotientGrading →+*ᵍ L.globalSectionRingGrading :=
    { toRingHom := Ideal.Quotient.lift I.toIdeal ev.toRingHom (fun a ha ↦ by
        rw [hI_eq, mem_globalSectionRingKer_iff] at ha; exact ha)
      map_mem := fun {d x} hx ↦ by
        obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
        exact ev.map_mem hp }
  have hF_mk (p : MvPolynomial (Fin (k + 1)) K) :
      F (Ideal.Quotient.mk I.toIdeal p) = ev p := rfl
  have hF_inj : Function.Injective F := by
    intro x y hxy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    rw [hI_eq, mem_globalSectionRingKer_iff, map_sub, sub_eq_zero]
    exact hxy
  have hF_surj : Function.Surjective F := fun y ↦ by
    obtain ⟨p, rfl⟩ := hsurj y
    exact ⟨Ideal.Quotient.mk I.toIdeal p, rfl⟩
  let eF : (MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal) ≃+* L.globalSectionRing :=
    RingEquiv.ofBijective F.toRingHom ⟨hF_inj, hF_surj⟩
  let G : L.globalSectionRingGrading →+*ᵍ I.quotientGrading :=
    { toRingHom := eF.symm.toRingHom
      map_mem := fun hy ↦ gradedInverse_mem F eF (fun _ ↦ rfl) hy }
  have hFG : Function.RightInverse G F := fun y ↦ eF.apply_symm_apply y
  have hGF : Function.LeftInverse G F := fun x ↦ eF.symm_apply_apply x
  have hF_X (m : Fin (k + 1)) :
      F (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X m)) = L.toGlobalDegreeOneSection (s m) :=
    (hF_mk (MvPolynomial.X m)).trans (globalSectionRingEvalGradedHom_X K L s m)
  have hF_C (r : K) : F (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C r)) =
      algebraMap Γ(X, ⊤) L.globalSectionRing (Scheme.Modules.baseRingToGlobalSections K X r) :=
    (hF_mk (MvPolynomial.C r)).trans (globalSectionRingEvalGradedHom_C K L s r)
  let f : X ⟶ Proj I.quotientGrading :=
    L.ampleOpenImmersionToProj hL ≫ (Proj.mapIso F G hFG hGF).hom
  have hpre_i (i : Fin (k + 1)) :
      f ⁻¹ᵁ Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) =
        L.obj.nonvanishingLocus (s i) := by
    rw [Scheme.Hom.comp_preimage, Proj.mapIso_hom F G hFG hGF, Proj.map_preimage_basicOpen,
      hF_X i, L.ampleOpenImmersionToProj_preimage_basicOpen hL Nat.one_pos
        (L.toGlobalDegreeOneSection_mem_grade_one (s i)),
      L.homogeneousNonvanishingLocus_toGlobalDegreeOneSection (s i)]
  have hs : L.IsGeneratingSectionFamily s := by
    rw [InvertibleSheaf.isGeneratingSectionFamily_iff]
    calc ⨆ i : Fin (k + 1), L.obj.nonvanishingLocus (s i)
        = ⨆ i : Fin (k + 1),
            f ⁻¹ᵁ Proj.basicOpen I.quotientGrading
              (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) :=
          iSup_congr fun i ↦ (hpre_i i).symm
      _ = f ⁻¹ᵁ (⨆ i : Fin (k + 1),
            Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))) :=
          (Scheme.Hom.preimage_iSup _ _).symm
      _ = f ⁻¹ᵁ ⊤ := by rw [I.iSup_basicOpen_eq_top]
      _ = ⊤ := f.preimage_top
  have hf_over : f.IsOver (Spec (.of K)) :=
    isOver_ampleOpenImmersion_comp_projMap K L hL I F G hFG hGF hF_C
  have _ : IsIso f :=
    isIso_ampleOpenImmersion_comp_projMap K L hL I F G hFG hGF hf_over hI_prime hI_irr
  refine ⟨asIso f, ?_, hs, ?_⟩
  · rwa [asIso_hom]
  · rw [asIso_hom]
    exact ampleOpenImmersion_comp_projMap_eq_toProjectiveSpace K L hL s I F G hFG hGF hF_X hF_C hs
      hpre_i

end ProjIsomorphismMatching

section MainBranches

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
private lemma isPolarizedProjectiveSpaceOver_of_deg_one
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (hd1 : snapperDiff K (List.replicate n L) (𝟙_ X.Modules) = 1)
    (hfin : ∀ t : ℕ, Module.finrank K Γ((L.npow t).obj, ⊤) = Nat.choose (t + n) n) :
    X.IsPolarizedProjectiveSpaceOver K n L := by
  have _ : IsIntegral X :=
    (inferInstance : X.IsSmoothProjectiveVarietyOver K).toIsSmoothVarietyOver.toIsVarietyOver
      |>.toIsIntegral
  have _ : IsProper (X ↘ Spec (.of K)) := inferInstance
  have hdimX : topologicalKrullDim X = (n : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (X ↘ Spec (.of K))
  have _ : Module.Finite K Γ(L.obj, ⊤) := moduleFinite_globalSections_invertible K L hL L
  have hfin1 : Module.finrank K Γ(L.obj, ⊤) = n + 1 := by
    rw [finrank_globalSections_eq_npow_one K L, hfin 1, Nat.add_comm 1]
    exact Nat.choose_succ_self_right n
  let b : Module.Basis (Fin (n + 1)) K Γ(L.obj, ⊤) :=
    Module.finBasisOfFinrankEq K Γ(L.obj, ⊤) hfin1
  let s : Fin (n + 1) → Γ(L.obj, ⊤) := fun i ↦ b i
  have hs_li : LinearIndependent K s := b.linearIndependent
  have hs0 : s 0 ≠ 0 := b.ne_zero 0
  let I := globalSectionRingKer K L s
  have hI_prime : I.toIdeal.IsPrime := isPrime_globalSectionRingKer K L s hs0
  have hI1 := globalSectionRingKer_degree_one_eq_zero K L s hs_li
  obtain ⟨r, hrn, hdimI⟩ := exists_dim_le_of_globalSectionRingKer K L s hs_li
  have hcodim := codim_succ_le_snapperDiff_of_linearIndependent K hdimX L hL s hs_li hrn hdimI
  rw [hd1] at hcodim
  have hr_eq : r = n := by omega
  rw [hr_eq] at hdimI
  have hht_le : I.toIdeal.height ≤ 0 := by
    simpa [Nat.sub_self] using ideal_height_le_of_ringKrullDim_quotient I.toIdeal hdimI le_rfl
  have _ : (botHomIdeal K n).toIdeal.IsPrime := Ideal.isPrime_bot
  have hbot_eq : (botHomIdeal K n).toIdeal = I.toIdeal :=
    (botHomIdeal K n).toIdeal.eq_of_le_of_height_le bot_le (hht_le.trans zero_le)
  have hsurj : Function.Surjective (globalSectionRingEvalGradedHom K L s) := by
    refine eval_surjective_of_forall_piece_surjective K L s fun t ↦ ?_
    let φ := evalPieceToNpow K L s t
    have _ : Module.Finite K Γ((L.npow t).obj, ⊤) :=
      moduleFinite_globalSections_invertible K L hL (L.npow t)
    have hφ_inj : Function.Injective φ := by
      intro p q hpq
      apply Subtype.ext
      have h0 : φ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      have hsub : p.1 - q.1 ∈ I.toIdeal := by
        rw [mem_globalSectionRingKer_iff]
        exact (evalPieceToNpow_eq_zero_iff K L s t (p - q)).mp h0
      rw [← hbot_eq] at hsub
      exact sub_eq_zero.mp hsub
    have hfin_eq : Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K t) =
        Module.finrank K Γ((L.npow t).obj, ⊤) := by
      rw [finrank_mvPoly_hom K n t, hfin t]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hφ_inj
  have hbot_irr : ¬ HomogeneousIdeal.irrelevant
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) ≤ botHomIdeal K n :=
    not_irrelevant_le_of_deg_one_eq_zero fun p hp hmem ↦ by
      rw [hbot_eq] at hmem; exact hI1 p hp hmem
  obtain ⟨e, he_over, hs_gen, hmatch⟩ :=
    exists_iso_proj_of_bijective_eval K L hL s (botHomIdeal K n) hbot_eq Ideal.isPrime_bot
      hbot_irr hsurj
  let e' : X ≅ projectiveSpace K n := e
  have he'_over : e'.hom.IsOver (Spec (.of K)) := he_over
  refine ⟨e', he'_over, ?_⟩
  rw [projClosedImmersionOfHomIdeal_bot] at hmatch
  have hmatch' : e'.hom = L.toProjectiveSpace K s hs_gen := by
    change e'.hom ≫ 𝟙 (projectiveSpace K n) = _ at hmatch
    rwa [Category.comp_id] at hmatch
  rw [hmatch', LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso
    (L.pullbackTwistingIsoOfToProjectiveSpace K s hs_gen)⟩

omit [CharZero K] [IsAlgClosed K] in
private lemma canonicalClass_projectiveSpace (n : ℕ) :
    let _ := SmoothOfRelativeDimension.smooth n (projectiveSpace K n ↘ Spec (.of K))
    LineBundleClass.mk (canonicalSheaf K (projectiveSpace K n)) =
      (LineBundleClass.mk (projectiveSpaceTwistingOne K n)) ^ (-(n + 1 : ℤ)) := by
  intro _
  let eP := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin (n + 1)))
  let P_sym := Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K))
  have _ : eP.inv.IsOver (Spec (.of K)) := inferInstance
  let _ := SmoothOfRelativeDimension.smooth n (P_sym ↘ Spec (.of K))
  have hcover := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K (Fin (n + 1) → K) id (by simp)
  have hsym_tw : LineBundleClass.mk
      (⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K))
        (-(n + 1 : ℤ)), inferInstance⟩ : InvertibleSheaf P_sym) =
      (LineBundleClass.mk (symTwistingOne K (Fin (n + 1) → K))) ^ (-(n + 1 : ℤ)) :=
    Proj.lineBundleClass_twistingSheaf_eq_zpow
      (_root_.SymmetricAlgebra.ι K (Fin (n + 1) → K))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin (n + 1) → K))
      hcover (-(n + 1 : ℤ))
  have hsym_can : LineBundleClass.mk (canonicalSheaf K P_sym) =
      (LineBundleClass.mk (symTwistingOne K (Fin (n + 1) → K))) ^ (-(n + 1 : ℤ)) := by
    rw [← hsym_tw, LineBundleClass.mk_eq_mk_iff]
    exact ⟨(projectiveSpaceSymCanonicalIso K n).symm⟩
  have hpb_can : LineBundleClass.pullback eP.inv (LineBundleClass.mk (canonicalSheaf K P_sym)) =
      LineBundleClass.mk (canonicalSheaf K (projectiveSpace K n)) := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨(SheafOfModules.isInvertible _).ι.mapIso (pullbackCanonicalSheafIso K eP.inv)⟩
  rw [← hpb_can, hsym_can, ← LineBundleClass.pullbackHom_apply, map_zpow,
    LineBundleClass.pullbackHom_apply, projectiveSpaceTwistingOne_def, LineBundleClass.pullback_mk]

private lemma not_deg_one_of_numericalAnticanonicalEqMul
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (heq : X.NumericalAnticanonicalEqMul K (n : ℤ) (LineBundleClass.mk L))
    (hd1 : snapperDiff K (List.replicate n L) (𝟙_ X.Modules) = 1)
    (hfin : ∀ t : ℕ, Module.finrank K Γ((L.npow t).obj, ⊤) = Nat.choose (t + n) n) : False := by
  have _ : IsIntegral X :=
    (inferInstance : X.IsSmoothProjectiveVarietyOver K).toIsSmoothVarietyOver.toIsVarietyOver
      |>.toIsIntegral
  have _ : IsProper (X ↘ Spec (.of K)) := inferInstance
  have _ : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have _ : (𝟙_ X.Modules).IsCoherent := inferInstance
  have _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of K))
  have _ : Smooth (projectiveSpace K n ↘ Spec (.of K)) :=
    SmoothOfRelativeDimension.smooth n (projectiveSpace K n ↘ Spec (.of K))
  obtain ⟨e, he_over, hL_pb⟩ :=
    isPolarizedProjectiveSpaceOver_of_deg_one K n L hL hd1 hfin
  have hcan_X : LineBundleClass.mk (canonicalSheaf K X) =
      (LineBundleClass.mk L) ^ (-(n + 1 : ℤ)) := by
    have hpb_can : LineBundleClass.pullback e.hom
        (LineBundleClass.mk (canonicalSheaf K (projectiveSpace K n))) =
        LineBundleClass.mk (canonicalSheaf K X) := by
      rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
      exact ⟨(SheafOfModules.isInvertible X).ι.mapIso (pullbackCanonicalSheafIso K e.hom)⟩
    rw [← hpb_can, canonicalClass_projectiveSpace K n, ← LineBundleClass.pullbackHom_apply,
      map_zpow, LineBundleClass.pullbackHom_apply, hL_pb]
  have hM_eq : LineBundleClass.mk ((L.zpow (n : ℤ)).tensorProduct (canonicalSheaf K X)) =
      LineBundleClass.mk L.dual := by
    rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_zpow, hcan_X, ← zpow_add,
      ← LineBundleClass.inv_mk, ← zpow_neg_one]
    congr 1; omega
  have hdim_succ : topologicalKrullDim X = (((n - 1) + 1 : ℕ) : WithBot ℕ∞) := by
    rw [Nat.sub_add_cancel hn]
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (X ↘ Spec (.of K))
  have hsnap0 := snapperDiff_zpow_tensor_canonical_eq_zero_of_numericalAnticanonicalEqMul K
    hdim_succ L hL (n : ℤ) heq
  have hlist_tail : List.Forall₂ (fun A B ↦ LineBundleClass.mk A = LineBundleClass.mk B)
      (List.replicate (n - 1) L) (List.replicate (n - 1) L) := by
    induction (n - 1) with
    | zero => exact List.Forall₂.nil
    | succ m ih => exact List.Forall₂.cons rfl ih
  have hlist : List.Forall₂ (fun A B ↦ LineBundleClass.mk A = LineBundleClass.mk B)
      (((L.zpow (n : ℤ)).tensorProduct (canonicalSheaf K X)) :: List.replicate (n - 1) L)
      (L.dual :: List.replicate (n - 1) L) :=
    List.Forall₂.cons hM_eq hlist_tail
  rw [snapperDiff_congr_list K hlist (𝟙_ X.Modules)] at hsnap0
  have hsuppX : supportDim (𝟙_ X.Modules) ≤
      (((List.replicate (n - 1) L).length + 1 : ℕ) : WithBot ℕ∞) := by
    rw [List.length_replicate]
    exact ((Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le).trans hdim_succ.le
  rw [snapperDiff_dual_left K L hL L (List.replicate (n - 1) L) (𝟙_ X.Modules) hsuppX] at hsnap0
  have hrep : L :: List.replicate (n - 1) L = List.replicate n L := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, List.replicate_succ]
  rw [hrep, hd1] at hsnap0
  omega

omit [CharZero K] in
private lemma isPolarizedHyperquadricOver_of_deg_two
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 2 ≤ n)
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (hd2 : snapperDiff K (List.replicate n L) (𝟙_ X.Modules) = 2)
    (hfin : ∀ t : ℕ, Module.finrank K Γ((L.npow t).obj, ⊤) =
      Nat.choose (t + n) n + Nat.choose (t + n - 1) n) :
    X.IsPolarizedHyperquadricOver K n L := by
  have _ : IsIntegral X :=
    (inferInstance : X.IsSmoothProjectiveVarietyOver K).toIsSmoothVarietyOver.toIsVarietyOver
      |>.toIsIntegral
  have _ : IsProper (X ↘ Spec (.of K)) := inferInstance
  have _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of K))
  have hdimX : topologicalKrullDim X = (n : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (X ↘ Spec (.of K))
  have _ : Module.Finite K Γ(L.obj, ⊤) := moduleFinite_globalSections_invertible K L hL L
  have hfin1 : Module.finrank K Γ(L.obj, ⊤) = n + 2 := by
    rw [finrank_globalSections_eq_npow_one K L, hfin 1]
    have h1 : Nat.choose (1 + n) n = n + 1 := by
      rw [Nat.add_comm 1]; exact Nat.choose_succ_self_right n
    have h2 : Nat.choose (1 + n - 1) n = 1 := by simp
    omega
  let b : Module.Basis (Fin (n + 2)) K Γ(L.obj, ⊤) :=
    Module.finBasisOfFinrankEq K Γ(L.obj, ⊤) hfin1
  let s : Fin (n + 2) → Γ(L.obj, ⊤) := fun i ↦ b i
  have hs_li : LinearIndependent K s := b.linearIndependent
  have hs0 : s 0 ≠ 0 := b.ne_zero 0
  let I := globalSectionRingKer K L s
  have hI_prime : I.toIdeal.IsPrime := isPrime_globalSectionRingKer K L s hs0
  have hI1 := globalSectionRingKer_degree_one_eq_zero K L s hs_li
  obtain ⟨r, hrn, hdimI⟩ := exists_dim_le_of_globalSectionRingKer K L s hs_li
  have hcodim := codim_succ_le_snapperDiff_of_linearIndependent K hdimX L hL s hs_li hrn hdimI
  rw [hd2] at hcodim
  have hr_ge : n ≤ r := by omega
  have hht_le : I.toIdeal.height ≤ 1 :=
    (ideal_height_le_of_ringKrullDim_quotient I.toIdeal hdimI hrn).trans
      (by exact_mod_cast (by omega : n + 1 - r ≤ 1))
  obtain ⟨q, hq, hq0, hqI⟩ : ∃ q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2,
      q ≠ 0 ∧ q ∈ I.toIdeal := by
    let φ2 := evalPieceToNpow K L s 2
    have _ : Module.Finite K Γ((L.npow 2).obj, ⊤) :=
      moduleFinite_globalSections_invertible K L hL (L.npow 2)
    have hlt : Module.finrank K Γ((L.npow 2).obj, ⊤) <
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K 2) := by
      rw [hfin 2, finrank_mvPoly_hom K (n + 1) 2]
      have hpas1 : Nat.choose (2 + (n + 1)) (n + 1) =
          Nat.choose (2 + n) (n + 1) + Nat.choose (2 + n) n := by
        have h := Nat.choose_succ_succ (2 + n) n
        have h3 : 2 + (n + 1) = (2 + n) + 1 := by omega
        rw [h3, h, Nat.add_comm]
      have hpas2 : Nat.choose (2 + n) (n + 1) =
          Nat.choose (1 + n) (n + 1) + Nat.choose (1 + n) n := by
        have h := Nat.choose_succ_succ (1 + n) n
        have h3 : 2 + n = (1 + n) + 1 := by omega
        rw [h3, h, Nat.add_comm]
      have hsub : 2 + n - 1 = 1 + n := by omega
      have hzero : Nat.choose (1 + n) (n + 1) = 1 := by
        have h3 : 1 + n = n + 1 := by omega
        rw [h3, Nat.choose_self]
      rw [hpas1, hpas2, hsub, hzero]; omega
    have hnot_inj : ¬ Function.Injective φ2 := fun hinj ↦
      not_le.mpr hlt (LinearMap.finrank_le_finrank_of_injective hinj)
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    obtain ⟨p, hp0, hp_ne⟩ := hnot_inj
    refine ⟨p.1, p.2, fun h ↦ hp_ne (Subtype.ext h),
      (mem_globalSectionRingKer_iff K L s p.1).mpr ((evalPieceToNpow_eq_zero_iff K L s 2 p).mp hp0)⟩
  have hq_irr : Irreducible q := irreducible_of_mem_prime_deg_two hI_prime hI1 hq hq0 hqI
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hQ_prime : (quadricHomIdeal K n q hq).toIdeal.IsPrime :=
    (Ideal.span_singleton_prime hq0).mpr hq_prime
  have hQ_le : (quadricHomIdeal K n q hq).toIdeal ≤ I.toIdeal :=
    (Ideal.span_singleton_le_iff_mem _).mpr hqI
  have hQ_ht : 1 ≤ (quadricHomIdeal K n q hq).toIdeal.height :=
    Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hq0)
  have hQ_eq : (quadricHomIdeal K n q hq).toIdeal = I.toIdeal :=
    (quadricHomIdeal K n q hq).toIdeal.eq_of_le_of_height_le hQ_le (hht_le.trans hQ_ht)
  have hsurj : Function.Surjective (globalSectionRingEvalGradedHom K L s) := by
    refine eval_surjective_of_forall_piece_surjective K L s fun t ↦ ?_
    let φ := evalPieceToNpow K L s t
    have _ : Module.Finite K Γ((L.npow t).obj, ⊤) :=
      moduleFinite_globalSections_invertible K L hL (L.npow t)
    have hker_fin : Module.finrank K (LinearMap.ker φ) =
        if t < 2 then 0 else Nat.choose (t - 2 + (n + 1)) (n + 1) := by
      split_ifs with ht
      · have hker_bot : LinearMap.ker φ = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro p hp
          apply Subtype.ext
          have hpI : p.1 ∈ (quadricHomIdeal K n q hq).toIdeal := by
            rw [hQ_eq, mem_globalSectionRingKer_iff]
            exact (evalPieceToNpow_eq_zero_iff K L s t p).mp hp
          exact (mem_span_quadric_hom_iff hq p.2 hpI).1 ht
        rw [hker_bot, finrank_bot]
      · have ht2 : 2 ≤ t := not_lt.mp ht
        let fKer : MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K (t - 2) →ₗ[K]
            LinearMap.ker φ :=
          { toFun := fun g ↦ ⟨⟨q * g.1, by
              have hm := SetLike.mul_mem_graded hq g.2
              rwa [Nat.add_sub_of_le ht2] at hm⟩, by
                have hmem : q * g.1 ∈ I.toIdeal := by
                  rw [← hQ_eq]
                  exact Ideal.mul_mem_right g.1 _ (Ideal.subset_span (Set.mem_singleton q))
                exact (evalPieceToNpow_eq_zero_iff K L s t _).mpr
                  ((mem_globalSectionRingKer_iff K L s (q * g.1)).mp hmem)⟩
            map_add' := fun g₁ g₂ ↦ Subtype.ext (Subtype.ext (mul_add q g₁.1 g₂.1))
            map_smul' := fun c g ↦ by
              apply Subtype.ext; apply Subtype.ext; exact mul_smul_comm c q g.1 }
        let eKer := LinearEquiv.ofBijective fKer
            ⟨fun g₁ g₂ h ↦ Subtype.ext (mul_left_cancel₀ hq0
                (congrArg (fun z : LinearMap.ker φ ↦ z.1.1) h)),
              fun ⟨p, hp⟩ ↦ by
                have hpI : p.1 ∈ (quadricHomIdeal K n q hq).toIdeal := by
                  rw [hQ_eq, mem_globalSectionRingKer_iff]
                  exact (evalPieceToNpow_eq_zero_iff K L s t p).mp hp
                obtain ⟨g, hg, hpg⟩ := (mem_span_quadric_hom_iff hq p.2 hpI).2 ht2
                exact ⟨⟨g, hg⟩, Subtype.ext (Subtype.ext hpg.symm)⟩⟩
        rw [← eKer.finrank_eq, finrank_mvPoly_hom K (n + 1) (t - 2)]
    have hrn_eq := LinearMap.finrank_range_add_finrank_ker φ
    rw [finrank_mvPoly_hom K (n + 1) t, hker_fin] at hrn_eq
    have hrange_fin : Module.finrank K (LinearMap.range φ) =
        Module.finrank K Γ((L.npow t).obj, ⊤) := by
      rw [hfin t]
      split_ifs at hrn_eq with ht
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht0 | ht1
        · have ht_eq : t = 0 := by omega
          subst ht_eq
          have h0 : Nat.choose (n - 1) n = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp only [Nat.zero_add, Nat.choose_self, h0, add_zero] at hrn_eq ⊢
          omega
        · subst ht1
          have h1 : Nat.choose (1 + (n + 1)) (n + 1) = n + 2 := by
            rw [Nat.add_comm 1]; exact Nat.choose_succ_self_right (n + 1)
          have h2 : Nat.choose (1 + n) n = n + 1 := by
            rw [Nat.add_comm 1]; exact Nat.choose_succ_self_right n
          have h3 : Nat.choose (1 + n - 1) n = 1 := by simp
          omega
      · have ht2 : 2 ≤ t := not_lt.mp ht
        have hpas1 : Nat.choose (t + (n + 1)) (n + 1) =
            Nat.choose (t + n) (n + 1) + Nat.choose (t + n) n := by
          have h := Nat.choose_succ_succ (t + n) n
          have h1 : t + (n + 1) = (t + n) + 1 := by omega
          rw [h1, h, Nat.add_comm]
        have hpas2 : Nat.choose (t + n) (n + 1) =
            Nat.choose (t + n - 1) (n + 1) + Nat.choose (t + n - 1) n := by
          have h := Nat.choose_succ_succ (t + n - 1) n
          have h1 : t + n = (t + n - 1) + 1 := by omega
          conv_lhs => rw [h1]
          rw [h, Nat.add_comm]
        have hsub : t - 2 + (n + 1) = t + n - 1 := by omega
        rw [hpas1, hpas2, hsub] at hrn_eq
        omega
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq hrange_fin
  have hQ_irr : ¬ HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K) ≤
      quadricHomIdeal K n q hq :=
    not_irrelevant_le_of_deg_one_eq_zero fun p hp hmem ↦ by
      rw [hQ_eq] at hmem; exact hI1 p hp hmem
  obtain ⟨e, he_over, hs_gen, hmatch⟩ :=
    exists_iso_proj_of_bijective_eval K L hL s (quadricHomIdeal K n q hq) hQ_eq hQ_prime
      hQ_irr hsurj
  let eQ : X ≅ quadricHypersurface K n q hq := e
  have heQ_over : eQ.hom.IsOver (Spec (.of K)) := he_over
  have hsm_Q : Smooth (quadricHypersurface K n q hq ↘ Spec (.of K)) := by
    have he_inv_over : eQ.inv ≫ (X ↘ Spec (.of K)) =
        quadricHypersurface K n q hq ↘ Spec (.of K) := by
      rw [← heQ_over.comp_over, Iso.inv_hom_id_assoc]
    rw [← he_inv_over]
    exact HasRingHomProperty.comp_of_isOpenImmersion @Smooth eQ.inv (X ↘ Spec (.of K)) inferInstance
  refine ⟨q, hq, hq0, hsm_Q, eQ, heQ_over, ?_⟩
  have hι_eq : projClosedImmersionOfHomIdeal K (n + 1) (quadricHomIdeal K n q hq) =
      quadricHypersurfaceι K n q hq :=
    Proj.map_congr (GradedRingHom.ext fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl) _ _
  have hcomp_eq : eQ.hom ≫ quadricHypersurfaceι K n q hq = L.toProjectiveSpace K s hs_gen := by
    change e.hom ≫ quadricHypersurfaceι K n q hq = _
    rw [← hι_eq, hmatch]
  rw [hcomp_eq, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso
    (L.pullbackTwistingIsoOfToProjectiveSpace K s hs_gen)⟩

end MainBranches

/-- Complete proof under standard Lean axioms of the Kobayashi–Ochiai Fano-index characterization
for all
$n \ge 1$. -/
theorem kobayashi_ochiai_fano_index_of_ge_one
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (hL : L.IsAmple) :
    (X.NumericalAnticanonicalGeMul K ((n : ℤ) + 1) (LineBundleClass.mk L) →
      X.IsPolarizedProjectiveSpaceOver K n L) ∧
    (X.NumericalAnticanonicalEqMul K (n : ℤ) (LineBundleClass.mk L) →
      X.IsPolarizedHyperquadricOver K n L) := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact kobayashi_ochiai_fano_index_one K X L hL
  · have hn2 : 2 ≤ n := hlt
    constructor
    · intro hge
      obtain ⟨hd1, hfin⟩ := hilbert_values_of_numericalAnticanonicalGeMul_succ K X n hn L hL hge
      exact isPolarizedProjectiveSpaceOver_of_deg_one K n L hL hd1 hfin
    · intro heq
      obtain ⟨hcases, hfin1, hfin2⟩ :=
        hilbert_values_of_numericalAnticanonicalEqMul K X n hn L hL heq
      rcases hcases with hd1 | hd2
      · exact False.elim (not_deg_one_of_numericalAnticanonicalEqMul K n hn L hL heq hd1
          (hfin1 hd1))
      · exact isPolarizedHyperquadricOver_of_deg_two K n hn2 L hL hd2 (hfin2 hd2)

end

end AlgebraicGeometry
