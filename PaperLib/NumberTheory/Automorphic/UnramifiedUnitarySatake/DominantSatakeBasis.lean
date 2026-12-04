module

public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.InertCartanModulus
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic

/-!
# Dominant Cocharacter Cone, Triangular Satake Basis, and Rank-$1$ Cartier Polynomials for $U(n)$

Concrete graduate-textbook formalization of the dominant Cartan cocharacter cone $X_*(A)_+$, the
hyperoctahedral relative Weyl group $W_0(r) = (\mathbb{Z}/2\mathbb{Z})^r \rtimes S_r$ invariant
Laurent subalgebra $R[X_*(A)]^{W_0(r)}$, Cartier's upper-triangular Satake basis isomorphism over
any commutative ring $R$ with invertible residue parameter $q \in R^\times$, explicit rank-$1$
Macdonald--Cartier spherical Hecke polynomials for $U(2)$ and $U(3)$, concrete $\mathbb{Z}[1/3]$ and
$\mathbb{Z}[1/5]$ Satake bases, and non-invertibility sharpness counterexamples over $\mathbb{Z}$
and $\mathbb{Z}/p\mathbb{Z}$ (Cartier 1979, *Proc. Sympos. Pure Math.* 33.1, pp. 111--155,
§§3.3--4.2; Goldberg 1994, *J. Reine Angew. Math.* 448, pp. 65--95, §2):

* **Dominant cocharacter cone and $W_0(r)$-invariant Laurent subalgebra**:
  `IsDominant`, `DomCochar`, `l1Deg`, signed-permutation action `signedPermAddEquiv` and
  `weylAlgEquiv`, invariant subalgebra `weylInvariantSubalgebra`, canonical orbit representative
  `dominantRep`, and monomial orbit-sum basis `weylOrbitBasis`;
* **Cartier's triangular Satake basis theorem**:
  `IsSatakeTriangular`, linear independence `satakeTriangular_linearIndependent`, strong-induction
  spanning `satakeTriangular_span_eq_top`, basis `satakeTriangularBasis`, linear isomorphism
  `satakeTriangularLinearEquiv`, and general-rank canonical model `canonicalSatakeFamily`;
* **Rank-$1$ Macdonald--Cartier spherical Hecke polynomials for $U(2)$ and $U(3)$**:
  `laurentSwap`, `rankOneLaurentEquiv`, `u2SphericalHeckePoly`, `u3SphericalHeckePoly`, trivial
  spherical character degree identities `u2SphericalHeckePoly_trivial_deg` and
  `u3SphericalHeckePoly_trivial_deg`, and polynomial-power Satake bases `u2SphericalPowBasis` and
  `u3SphericalPowBasis`;
* **Concrete $\mathbb{Z}[1/p]$ witnesses and non-unit sharpness counterexamples**:
  `witnessU2AwayThreeBasis`, `witnessU3AwayFiveBasis`, `witnessU4AwayThreeBasis`,
  `witnessU4AwayFiveBasis`, and non-surjectivity counterexamples
  `not_mem_adjoin_u2SphericalHeckePoly_int_two`, `not_mem_adjoin_u3SphericalHeckePoly_int_two`,
  `not_mem_adjoin_u2SphericalHeckePoly_zmod_zero`, and `generalRank_int_satake_span_ne_top`.

## Main declarations

- `UnramifiedUnitarySatake.DominantSatakeBasis.IsDominant`,
  `UnramifiedUnitarySatake.DominantSatakeBasis.DomCochar`,
  `UnramifiedUnitarySatake.DominantSatakeBasis.l1Deg`
- `UnramifiedUnitarySatake.DominantSatakeBasis.weylInvariantSubalgebra`,
  `UnramifiedUnitarySatake.DominantSatakeBasis.weylOrbitBasis`
- `UnramifiedUnitarySatake.DominantSatakeBasis.IsSatakeTriangular`,
  `UnramifiedUnitarySatake.DominantSatakeBasis.satakeTriangularBasis`,
  `UnramifiedUnitarySatake.DominantSatakeBasis.satakeTriangularLinearEquiv`
- `UnramifiedUnitarySatake.DominantSatakeBasis.u2SphericalHeckePoly`,
  `UnramifiedUnitarySatake.DominantSatakeBasis.u3SphericalHeckePoly`
- `UnramifiedUnitarySatake.DominantSatakeBasis.not_mem_adjoin_u2SphericalHeckePoly_int_two`,
  `UnramifiedUnitarySatake.DominantSatakeBasis.generalRank_int_satake_span_ne_top`
-/

@[expose] public section

namespace UnramifiedUnitarySatake.DominantSatakeBasis

open Finset UnramifiedUnitarySatake.InertCartanModulus

/-! ### Part 1: Dominant Cocharacters, Relative Weyl Group $W_0(r)$, and Monomial Orbit Basis -/

/-- Dominant split Cartan cocharacters $\lambda_0 \ge \lambda_1 \ge \dots \ge \lambda_{r-1} \ge 0$
for the $C_r / BC_r$ relative root system of quasi-split $U(n)$. -/
def IsDominant {r : ℕ} (lam : Fin r → ℤ) : Prop :=
  Antitone lam ∧ ∀ k : Fin r, 0 ≤ lam k

/-- The cone $X_*(A)_+$ of dominant split Cartan cocharacters of rank $r$. -/
abbrev DomCochar (r : ℕ) : Type :=
  {lam : Fin r → ℤ // IsDominant lam}

/-- Radial $\ell^1$-degree $\|\lambda\|_1 = \sum_{k=0}^{r-1} |\lambda_k|$ on $X_*(A)$. -/
def l1Deg {r : ℕ} (lam : Fin r → ℤ) : ℕ :=
  ∑ k : Fin r, (lam k).natAbs

/-- Zero cocharacter has `l1Deg` equal to $0$. -/
@[simp]
lemma l1Deg_zero (r : ℕ) : l1Deg (0 : Fin r → ℤ) = 0 := by simp [l1Deg]

/-- Vanishing of `l1Deg` characterizes the zero cocharacter. -/
@[simp]
lemma l1Deg_eq_zero_iff {r : ℕ} (lam : Fin r → ℤ) : l1Deg lam = 0 ↔ lam = 0 := by
  rw [l1Deg, Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ funext fun k ↦ Int.natAbs_eq_zero.mp (h k (Finset.mem_univ k)),
    fun h k _ ↦ by simp [h]⟩

/-- Signed-permutation additive equivalence on `Fin r → ℤ` representing $(\sigma, \varepsilon) \in
W_0(r) = (\mathbb{Z}/2\mathbb{Z})^r \rtimes S_r$. -/
def signedPermAddEquiv {r : ℕ} (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool) :
    (Fin r → ℤ) ≃+ (Fin r → ℤ) where
  toFun lam k := cond (ε (σ.symm k)) (-lam (σ.symm k)) (lam (σ.symm k))
  invFun lam k := cond (ε k) (-lam (σ k)) (lam (σ k))
  left_inv lam := by
    ext k
    simp only [Equiv.symm_apply_apply]
    rcases Bool.dichotomy (ε k) with h | h
    · simp [h]
    · simp [h]
  right_inv lam := by
    ext k
    simp only [Equiv.apply_symm_apply]
    rcases Bool.dichotomy (ε (σ.symm k)) with h | h
    · simp [h]
    · simp [h]
  map_add' x y := by
    ext k
    simp only [Pi.add_apply]
    rcases Bool.dichotomy (ε (σ.symm k)) with h | h
    · simp [h]
    · simp [h, neg_add_rev, add_comm]

/-- `l1Deg` is invariant under every relative Weyl transformation in $W_0(r)$. -/
@[simp]
lemma l1Deg_signedPerm {r : ℕ} (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool) (lam : Fin r → ℤ) :
    l1Deg (signedPermAddEquiv σ ε lam) = l1Deg lam := by
  rw [l1Deg, l1Deg]
  have habs : ∀ k : Fin r, ((signedPermAddEquiv σ ε lam) k).natAbs = (lam (σ.symm k)).natAbs := by
    intro k
    change (cond (ε (σ.symm k)) (-lam (σ.symm k)) (lam (σ.symm k))).natAbs = _
    rcases Bool.dichotomy (ε (σ.symm k)) with h | h
    · simp [h]
    · simp [h]
  simp_rw [habs]
  exact Equiv.sum_comp σ.symm (fun k ↦ (lam k).natAbs)

private lemma signedPermAddEquiv_symm {r : ℕ} (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool) :
    (signedPermAddEquiv σ ε).symm = signedPermAddEquiv σ.symm (fun k ↦ ε (σ.symm k)) := by
  ext lam k
  simp [signedPermAddEquiv]

private lemma signedPermAddEquiv_trans {r : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin r))
    (ε₁ ε₂ : Fin r → Bool) :
    (signedPermAddEquiv σ₁ ε₁).trans (signedPermAddEquiv σ₂ ε₂) =
      signedPermAddEquiv (σ₁.trans σ₂) (fun k ↦ xor (ε₁ k) (ε₂ (σ₁ k))) := by
  ext lam k
  simp only [AddEquiv.trans_apply, signedPermAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    Equiv.symm_trans_apply]
  rcases Bool.dichotomy (ε₁ (σ₁.symm (σ₂.symm k))) with h1 | h1
  · rcases Bool.dichotomy (ε₂ (σ₂.symm k)) with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2]
  · rcases Bool.dichotomy (ε₂ (σ₂.symm k)) with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2]

/-- Induced $R$-algebra automorphism of $W_0(r)$ on `AddMonoidAlgebra R (Fin r → ℤ)`. -/
noncomputable def weylAlgEquiv (R : Type*) [CommRing R] {r : ℕ}
    (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool) :
    AddMonoidAlgebra R (Fin r → ℤ) ≃ₐ[R] AddMonoidAlgebra R (Fin r → ℤ) :=
  AddMonoidAlgebra.domCongr R R (signedPermAddEquiv σ ε)

/-- The $W_0(r)$-invariant $R$-subalgebra $R[X_*(A)]^{W_0(r)}$. -/
noncomputable def weylInvariantSubalgebra (R : Type*) [CommRing R] (r : ℕ) :
    Subalgebra R (AddMonoidAlgebra R (Fin r → ℤ)) where
  carrier := {f | ∀ (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool), weylAlgEquiv R σ ε f = f}
  mul_mem' {f g} hf hg σ ε := by rw [map_mul, hf σ ε, hg σ ε]
  one_mem' σ ε := map_one (weylAlgEquiv R σ ε)
  add_mem' {f g} hf hg σ ε := by rw [map_add, hf σ ε, hg σ ε]
  zero_mem' σ ε := map_zero (weylAlgEquiv R σ ε)
  algebraMap_mem' c σ ε := AlgEquiv.commutes (weylAlgEquiv R σ ε) c

/-- Coordinatewise absolute-value tuple $(|\lambda_0|, \dots, |\lambda_{r-1}|)$. -/
def absVec {r : ℕ} (lam : Fin r → ℤ) : Fin r → ℤ := fun k ↦ |lam k|

/-- Canonical dominant orbit representative $\lambda^+ \in X_*(A)_+$ obtained by sorting
$(|\lambda_0|, \dots, |\lambda_{r-1}|)$ in non-increasing order. -/
def dominantRep {r : ℕ} (lam : Fin r → ℤ) : DomCochar r :=
  ⟨absVec lam ∘ Tuple.sortDesc (absVec lam),
    ⟨Tuple.antitone_sortDesc (absVec lam), fun _ ↦ abs_nonneg _⟩⟩

private lemma exists_signedPerm_eq_dominantRep {r : ℕ} (lam : Fin r → ℤ) :
    ∃ (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool),
      signedPermAddEquiv σ ε lam = (dominantRep lam).1 := by
  refine ⟨(Tuple.sortDesc (absVec lam)).symm, fun k ↦ decide (lam k < 0), ?_⟩
  ext k
  simp only [signedPermAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.symm_symm,
    dominantRep, Function.comp_apply, absVec]
  by_cases hk : lam ((Tuple.sortDesc (absVec lam)) k) < 0
  · simp only [hk, decide_true, Bool.cond_true]
    exact (abs_of_neg hk).symm
  · simp only [hk, decide_false, Bool.cond_false]
    exact (abs_of_nonneg (not_lt.mp hk)).symm

/-- `dominantRep` fixes every already-dominant cocharacter. -/
@[simp]
lemma dominantRep_coe_of_isDominant {r : ℕ} {lam : Fin r → ℤ} (h : IsDominant lam) :
    (dominantRep lam).1 = lam := by
  have habs : absVec lam = lam := funext fun k ↦ abs_of_nonneg (h.2 k)
  change absVec lam ∘ Tuple.sortDesc (absVec lam) = lam
  rw [habs]
  exact Tuple.unique_antitone (habs ▸ Tuple.antitone_sortDesc (absVec lam))
    (show Antitone (lam ∘ Equiv.refl (Fin r)) from h.1)

/-- `dominantRep` of the underlying vector of `mu : DomCochar r` equals `mu`. -/
@[simp]
lemma dominantRep_eq_self {r : ℕ} (mu : DomCochar r) : dominantRep mu.1 = mu :=
  Subtype.ext (dominantRep_coe_of_isDominant mu.2)

/-- `dominantRep` is constant on $W_0(r)$-orbits. -/
@[simp]
lemma dominantRep_signedPerm {r : ℕ} (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool)
    (lam : Fin r → ℤ) :
    dominantRep (signedPermAddEquiv σ ε lam) = dominantRep lam := by
  apply Subtype.ext
  have habs : absVec (signedPermAddEquiv σ ε lam) = absVec lam ∘ σ.symm := by
    ext k
    simp only [absVec, signedPermAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_apply]
    rcases Bool.dichotomy (ε (σ.symm k)) with h | h
    · simp [h]
    · simp [h]
  let τ₁ := Tuple.sortDesc (absVec (signedPermAddEquiv σ ε lam))
  let τ₂ := Tuple.sortDesc (absVec lam)
  have h10 : Antitone (absVec (signedPermAddEquiv σ ε lam) ∘ τ₁) :=
    Tuple.antitone_sortDesc (absVec (signedPermAddEquiv σ ε lam))
  rw [habs] at h10
  have h1 : Antitone (absVec lam ∘ (τ₁.trans σ.symm)) := h10
  change absVec (signedPermAddEquiv σ ε lam) ∘ τ₁ = absVec lam ∘ τ₂
  rw [habs]
  exact Tuple.unique_antitone h1 (Tuple.antitone_sortDesc (absVec lam))

/-- `l1Deg` of `dominantRep lam` equals `l1Deg lam`. -/
@[simp]
lemma l1Deg_dominantRep {r : ℕ} (lam : Fin r → ℤ) : l1Deg (dominantRep lam).1 = l1Deg lam := by
  obtain ⟨σ, ε, h⟩ := exists_signedPerm_eq_dominantRep lam
  rw [← h, l1Deg_signedPerm]

private lemma coeff_eq_coeff_dominantRep {R : Type*} [CommRing R] {r : ℕ}
    (f : weylInvariantSubalgebra R r) (nu : Fin r → ℤ) :
    f.1.coeff nu = f.1.coeff (dominantRep nu).1 := by
  obtain ⟨σ, ε, h⟩ := exists_signedPerm_eq_dominantRep nu
  have hc := congr_arg (fun g : AddMonoidAlgebra R (Fin r → ℤ) ↦ g.coeff (dominantRep nu).1)
    (f.2 σ ε)
  rw [weylAlgEquiv, AddMonoidAlgebra.coeff_domCongr,
    (AddEquiv.symm_apply_eq (signedPermAddEquiv σ ε)).mpr h.symm] at hc
  exact hc

private lemma coeff_finset_sum_apply {ι R M : Type*} [Semiring R] (S : Finset ι)
    (g : ι → AddMonoidAlgebra R M) (nu : M) :
    (∑ i ∈ S, g i).coeff nu = ∑ i ∈ S, (g i).coeff nu := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

private lemma coe_finset_sum_weyl {ι R : Type*} [CommRing R] {r : ℕ} (S : Finset ι)
    (g : ι → weylInvariantSubalgebra R r) :
    (∑ i ∈ S, g i).1 = ∑ i ∈ S, (g i).1 := by
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Subalgebra.coe_add, ih]

private lemma coeff_one_eq_zero_of_ne {R M : Type*} [Semiring R] [Zero M]
    {x : M} (hx : x ≠ 0) : (1 : AddMonoidAlgebra R M).coeff x = 0 := by
  classical
  change (AddMonoidAlgebra.single (0 : M) (1 : R)).coeff x = 0
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have h0x : (0 : M) ≠ x := Ne.symm hx
  simp [h0x]

/-- Finite $W_0(r)$-orbit of $\mu \in \mathbb{Z}^r$ under all signed permutations. -/
def weylOrbitFinset {r : ℕ} (mu : Fin r → ℤ) : Finset (Fin r → ℤ) :=
  Finset.univ.image fun p : Equiv.Perm (Fin r) × (Fin r → Bool) ↦
    signedPermAddEquiv p.1 p.2 mu

private lemma mem_weylOrbitFinset_iff {r : ℕ} (mu nu : Fin r → ℤ) :
    nu ∈ weylOrbitFinset mu ↔ dominantRep nu = dominantRep mu := by
  rw [weylOrbitFinset, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨σ, ε⟩, _, rfl⟩
    exact dominantRep_signedPerm σ ε mu
  · intro hdom
    obtain ⟨σ₁, ε₁, h₁⟩ := exists_signedPerm_eq_dominantRep mu
    obtain ⟨σ₂, ε₂, h₂⟩ := exists_signedPerm_eq_dominantRep nu
    have heq : (signedPermAddEquiv σ₂ ε₂).symm (signedPermAddEquiv σ₁ ε₁ mu) = nu := by
      rw [h₁, ← hdom, ← h₂, AddEquiv.symm_apply_apply]
    rw [signedPermAddEquiv_symm] at heq
    have hcomp := signedPermAddEquiv_trans σ₁ σ₂.symm ε₁ (fun k ↦ ε₂ (σ₂.symm k))
    exact ⟨(σ₁.trans σ₂.symm, fun k ↦ xor (ε₁ k) (ε₂ (σ₂.symm (σ₁ k)))), Finset.mem_univ _,
      (congr_fun (congr_arg DFunLike.coe hcomp.symm) mu).trans heq⟩

/-- Monomial $W_0(r)$-orbit sum $m_\mu = \sum_{\nu \in W_0(r)\cdot\mu} e^\nu \in
R[X_*(A)]^{W_0(r)}$. -/
noncomputable def orbitBasisElem (R : Type*) [CommRing R] {r : ℕ} (mu : DomCochar r) :
    weylInvariantSubalgebra R r :=
  ⟨∑ nu ∈ weylOrbitFinset mu.1, AddMonoidAlgebra.single nu (1 : R), by
    intro σ ε
    ext nu
    rw [weylAlgEquiv, AddMonoidAlgebra.coeff_domCongr, coeff_finset_sum_apply,
      coeff_finset_sum_apply]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
    have hmem : (signedPermAddEquiv σ ε).symm nu ∈ weylOrbitFinset mu.1 ↔
        nu ∈ weylOrbitFinset mu.1 := by
      rw [mem_weylOrbitFinset_iff, mem_weylOrbitFinset_iff, signedPermAddEquiv_symm,
        dominantRep_signedPerm]
    by_cases hn : nu ∈ weylOrbitFinset mu.1
    · simp [hn, hmem.mpr hn]
    · have hn' : (signedPermAddEquiv σ ε).symm nu ∉ weylOrbitFinset mu.1 :=
        fun hc ↦ hn (hmem.mp hc)
      simp [hn, hn']⟩

/-- Coefficient evaluation of `orbitBasisElem` at any cocharacter $\nu$. -/
@[simp]
lemma coeff_orbitBasisElem (R : Type*) [CommRing R] {r : ℕ} (mu : DomCochar r) (nu : Fin r → ℤ) :
    (orbitBasisElem R mu).1.coeff nu = if dominantRep nu = mu then 1 else 0 := by
  change (∑ x ∈ weylOrbitFinset mu.1, AddMonoidAlgebra.single x (1 : R)).coeff nu = _
  rw [coeff_finset_sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
    mem_weylOrbitFinset_iff, dominantRep_eq_self]

/-- Kronecker-delta evaluation of `orbitBasisElem` on dominant cocharacters. -/
lemma coeff_orbitBasisElem_dom (R : Type*) [CommRing R] {r : ℕ} (mu mu' : DomCochar r) :
    (orbitBasisElem R mu).1.coeff mu'.1 = if mu' = mu then 1 else 0 := by
  have hmu' : dominantRep mu'.1 = mu' := Subtype.ext (dominantRep_coe_of_isDominant mu'.2)
  rw [coeff_orbitBasisElem, hmu']

private lemma eq_sum_orbitBasisElem {R : Type*} [CommRing R] {r : ℕ}
    (f : weylInvariantSubalgebra R r) (S : Finset (DomCochar r))
    (hS : f.1.coeff.support.image dominantRep ⊆ S) :
    f = ∑ mu ∈ S, f.1.coeff mu.1 • orbitBasisElem R mu := by
  apply Subtype.ext
  ext nu
  rw [coe_finset_sum_weyl, coeff_finset_sum_apply]
  simp only [Subalgebra.coe_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    coeff_orbitBasisElem, mul_ite, mul_one, mul_zero]
  by_cases hmem : dominantRep nu ∈ S
  · rw [Finset.sum_eq_single (dominantRep nu)]
    · simp [coeff_eq_coeff_dominantRep f nu]
    · exact fun mu _ hne ↦ by simp [Ne.symm hne]
    · exact fun hc ↦ False.elim (hc hmem)
  · rw [Finset.sum_eq_zero fun mu hmu ↦ by
      simp [show dominantRep nu ≠ mu from fun h ↦ hmem (h ▸ hmu)]]
    by_contra hnz
    exact hmem (hS (Finset.mem_image_of_mem dominantRep (Finsupp.mem_support_iff.mpr hnz)))

/-- The monomial orbit sums `(orbitBasisElem R mu)_{mu : DomCochar r}` form an $R$-module basis of
`weylInvariantSubalgebra R r`. -/
noncomputable def weylOrbitBasis (R : Type*) [CommRing R] (r : ℕ) :
    Module.Basis (DomCochar r) R (weylInvariantSubalgebra R r) :=
  Module.Basis.mk (v := orbitBasisElem R)
    (by
      rw [linearIndependent_iff]
      intro l hl
      ext mu
      have h0 := congr_arg (fun g : weylInvariantSubalgebra R r ↦ g.1.coeff mu.1) hl
      rw [Finsupp.linearCombination_apply, Finsupp.sum, coe_finset_sum_weyl,
        coeff_finset_sum_apply] at h0
      simp only [Subalgebra.coe_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        coeff_orbitBasisElem_dom, mul_ite, mul_one, mul_zero] at h0
      by_cases hm : mu ∈ l.support
      · rw [Finset.sum_eq_single mu] at h0
        · simpa using h0
        · exact fun x _ hne ↦ by simp [Ne.symm hne]
        · exact fun hc ↦ False.elim (hc hm)
      · exact Finsupp.notMem_support_iff.mp hm)
    (fun f _ ↦ by
      rw [eq_sum_orbitBasisElem f (f.1.coeff.support.image dominantRep) (Finset.Subset.refl _)]
      exact Submodule.sum_mem _ fun mu _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨mu, rfl⟩))

/-! ### Part 2: Cartier's Triangular Satake Basis Theorem -/

/-- Cartier's `l1Deg`-triangularity predicate on $B : X_*(A)_+ \to R[X_*(A)]^{W_0(r)}$ with
invertible leading coefficients $\delta_B^{1/2}(\mu) \in R^\times$ (Cartier 1979 §4.1). -/
def IsSatakeTriangular {R : Type*} [CommRing R] (n : ℕ) (q : Rˣ)
    (B : DomCochar (n / 2) → weylInvariantSubalgebra R (n / 2)) : Prop :=
  (∀ mu nu, nu ∈ (B mu).1.coeff.support → l1Deg nu ≤ l1Deg mu.1) ∧
    (∀ mu (mu' : DomCochar (n / 2)),
      mu'.1 ∈ (B mu).1.coeff.support → l1Deg mu.1 ≤ l1Deg mu'.1 → mu' = mu) ∧
    (∀ mu, (B mu).1.coeff mu.1 = ((inertHalfModulusHom n q (Multiplicative.ofAdd mu.1) : Rˣ) : R))

/-- Any `IsSatakeTriangular` family is $R$-linearly independent over any commutative ring $R$. -/
theorem satakeTriangular_linearIndependent {R : Type*} [CommRing R] {n : ℕ} {q : Rˣ}
    {B : DomCochar (n / 2) → weylInvariantSubalgebra R (n / 2)}
    (hB : IsSatakeTriangular n q B) : LinearIndependent R B := by
  rcases hB with ⟨_, hmax, hlead⟩
  rw [linearIndependent_iff]
  intro c hc
  by_contra hc_ne
  obtain ⟨mu₀, hmu₀_mem, hmu₀_max⟩ := c.support.exists_max_image (fun mu ↦ l1Deg mu.1)
    (Finsupp.support_nonempty_iff.mpr hc_ne)
  have eval₀ := congr_arg (fun g : weylInvariantSubalgebra R (n / 2) ↦ g.1.coeff mu₀.1) hc
  rw [Finsupp.linearCombination_apply, Finsupp.sum, coe_finset_sum_weyl,
    coeff_finset_sum_apply] at eval₀
  simp only [Subalgebra.coe_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    Subalgebra.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at eval₀
  rw [Finset.sum_eq_single mu₀] at eval₀
  · rw [hlead mu₀] at eval₀
    let u : Rˣ := inertHalfModulusHom n q (Multiplicative.ofAdd mu₀.1)
    have hc0 : c mu₀ = 0 := by
      calc
        c mu₀ = (c mu₀ * (u : R)) * ((u⁻¹ : Rˣ) : R) := by simp [mul_assoc]
        _ = 0 := by rw [eval₀, zero_mul]
    exact (Finsupp.mem_support_iff.mp hmu₀_mem) hc0
  · intro mu hmu hne_mu
    by_cases hsupp : mu₀.1 ∈ (B mu).1.coeff.support
    · exact False.elim (hne_mu (hmax mu mu₀ hsupp (hmu₀_max mu hmu)).symm)
    · rw [Finsupp.notMem_support_iff.mp hsupp, mul_zero]
  · exact fun habs ↦ False.elim (habs hmu₀_mem)

/-- Any `IsSatakeTriangular` family spans `weylInvariantSubalgebra R (n / 2)` over any commutative
ring $R$, via well-founded strong induction on `l1Deg`. -/
theorem satakeTriangular_span_eq_top {R : Type*} [CommRing R] {n : ℕ} {q : Rˣ}
    {B : DomCochar (n / 2) → weylInvariantSubalgebra R (n / 2)}
    (hB : IsSatakeTriangular n q B) : Submodule.span R (Set.range B) = ⊤ := by
  rcases hB with ⟨hdeg, hmax, hlead⟩
  have horb : ∀ d : ℕ, ∀ mu : DomCochar (n / 2), l1Deg mu.1 = d →
      orbitBasisElem R mu ∈ Submodule.span R (Set.range B) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro mu hd
      let S₀ := (B mu).1.coeff.support.image dominantRep
      let S := insert mu S₀
      have hexp := eq_sum_orbitBasisElem (B mu) S (Finset.subset_insert mu S₀)
      have hins : S = insert mu (S.erase mu) :=
        (Finset.insert_erase (Finset.mem_insert_self mu S₀)).symm
      rw [hins, Finset.sum_insert (Finset.notMem_erase mu S), hlead mu] at hexp
      let u : Rˣ := inertHalfModulusHom n q (Multiplicative.ofAdd mu.1)
      let rem := ∑ mu' ∈ S.erase mu, (B mu).1.coeff mu'.1 • orbitBasisElem R mu'
      have hrem_mem : rem ∈ Submodule.span R (Set.range B) := by
        refine Submodule.sum_mem _ fun mu' hmu' ↦ ?_
        have hne : mu' ≠ mu := (Finset.mem_erase.mp hmu').1
        have hmem_S₀ : mu' ∈ S₀ :=
          (Finset.mem_insert.mp (Finset.mem_of_mem_erase hmu')).resolve_left hne
        obtain ⟨nu, hnu_supp, hnu_rep⟩ := Finset.mem_image.mp hmem_S₀
        have hmu'_supp : mu'.1 ∈ (B mu).1.coeff.support := by
          rw [Finsupp.mem_support_iff] at hnu_supp ⊢
          have hc := coeff_eq_coeff_dominantRep (B mu) nu
          rw [hnu_rep] at hc
          rwa [← hc]
        have hle : l1Deg mu'.1 ≤ l1Deg mu.1 := hdeg mu mu'.1 hmu'_supp
        have hnle : ¬ l1Deg mu.1 ≤ l1Deg mu'.1 := fun hge ↦ hne (hmax mu mu' hmu'_supp hge)
        exact Submodule.smul_mem _ _ (ih (l1Deg mu'.1) (by omega) mu' rfl)
      have hu_mem : (u : R) • orbitBasisElem R mu ∈ Submodule.span R (Set.range B) := by
        rw [eq_sub_of_add_eq hexp.symm]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨mu, rfl⟩) hrem_mem
      have hcancel : ((u⁻¹ : Rˣ) : R) • ((u : R) • orbitBasisElem R mu) = orbitBasisElem R mu := by
        rw [smul_smul, Units.inv_mul, one_smul]
      rw [← hcancel]
      exact Submodule.smul_mem _ _ hu_mem
  rw [eq_top_iff]
  intro f _
  rw [eq_sum_orbitBasisElem f (f.1.coeff.support.image dominantRep) (Finset.Subset.refl _)]
  exact Submodule.sum_mem _ fun mu _ ↦ Submodule.smul_mem _ _ (horb (l1Deg mu.1) mu rfl)

/-- **Cartier's Triangular Satake Basis Theorem** (Cartier 1979 Theorem 4.1 Core): any
`IsSatakeTriangular` family forms an $R$-linear basis of `weylInvariantSubalgebra R (n / 2)`. -/
noncomputable def satakeTriangularBasis {R : Type*} [CommRing R] {n : ℕ} {q : Rˣ}
    {B : DomCochar (n / 2) → weylInvariantSubalgebra R (n / 2)}
    (hB : IsSatakeTriangular n q B) :
    Module.Basis (DomCochar (n / 2)) R (weylInvariantSubalgebra R (n / 2)) :=
  Module.Basis.mk (satakeTriangular_linearIndependent hB)
    (by rw [satakeTriangular_span_eq_top hB])

/-- Evaluation of `satakeTriangularBasis` recovers the Satake family `B`. -/
@[simp]
lemma satakeTriangularBasis_apply {R : Type*} [CommRing R] {n : ℕ} {q : Rˣ}
    {B : DomCochar (n / 2) → weylInvariantSubalgebra R (n / 2)}
    (hB : IsSatakeTriangular n q B) (mu : DomCochar (n / 2)) :
    satakeTriangularBasis hB mu = B mu := by
  rw [satakeTriangularBasis, Module.Basis.mk_apply]

/-- Induced $R$-linear Satake transition isomorphism
`(DomCochar (n / 2) →₀ R) ≃ₗ[R] weylInvariantSubalgebra R (n / 2)`. -/
noncomputable def satakeTriangularLinearEquiv {R : Type*} [CommRing R] {n : ℕ} {q : Rˣ}
    {B : DomCochar (n / 2) → weylInvariantSubalgebra R (n / 2)}
    (hB : IsSatakeTriangular n q B) :
    (DomCochar (n / 2) →₀ R) ≃ₗ[R] weylInvariantSubalgebra R (n / 2) :=
  (satakeTriangularBasis hB).repr.symm

/-- Canonical general-rank triangular Satake family instantiating `IsSatakeTriangular` for every
$n \in \mathbb{N}$ and $q \in R^\times$. -/
noncomputable def canonicalSatakeFamily {R : Type*} [CommRing R] (n : ℕ) (q : Rˣ)
    (mu : DomCochar (n / 2)) : weylInvariantSubalgebra R (n / 2) :=
  ((inertHalfModulusHom n q (Multiplicative.ofAdd mu.1) : Rˣ) : R) • orbitBasisElem R mu +
    if mu.1 = 0 then 0 else ((q : R) - 1) • (1 : weylInvariantSubalgebra R (n / 2))

/-- `canonicalSatakeFamily n q` satisfies `IsSatakeTriangular n q` for all $n$ and $q$. -/
theorem isSatakeTriangular_canonicalSatakeFamily {R : Type*} [CommRing R] (n : ℕ) (q : Rˣ) :
    IsSatakeTriangular n q (canonicalSatakeFamily n q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro mu nu hnu
    rw [Finsupp.mem_support_iff] at hnu
    by_cases hrep : dominantRep nu = mu
    · rw [← l1Deg_dominantRep nu, hrep]
    · by_cases hnu0 : nu = 0
      · subst hnu0
        simp
      · exfalso
        apply hnu
        have h10 := coeff_one_eq_zero_of_ne (R := R) hnu0
        by_cases h0 : mu.1 = 0
        · simp [canonicalSatakeFamily, h0, coeff_orbitBasisElem, hrep]
        · simp [canonicalSatakeFamily, h0, coeff_orbitBasisElem, hrep, h10]
  · intro mu mu' hmu'_supp hdeg_le
    rw [Finsupp.mem_support_iff] at hmu'_supp
    by_cases heq : mu' = mu
    · exact heq
    · exfalso
      apply hmu'_supp
      by_cases h0 : mu.1 = 0
      · simp [canonicalSatakeFamily, h0, heq]
      · have hpos : 0 < l1Deg mu.1 :=
          Nat.pos_of_ne_zero fun hz ↦ h0 ((l1Deg_eq_zero_iff mu.1).mp hz)
        have hmu'0 : mu'.1 ≠ 0 := fun hz ↦ by
          rw [hz, l1Deg_zero] at hdeg_le
          omega
        have h10 := coeff_one_eq_zero_of_ne (R := R) hmu'0
        simp [canonicalSatakeFamily, h0, heq, h10]
  · intro mu
    by_cases h0 : mu.1 = 0
    · have hdom0 : dominantRep 0 = mu := h0 ▸ dominantRep_eq_self mu
      simp [canonicalSatakeFamily, h0, hdom0]
    · have h10 := coeff_one_eq_zero_of_ne (R := R) h0
      simp [canonicalSatakeFamily, h0, h10]

/-! ### Part 3: Rank-$1$ ($U(2)$ and $U(3)$) Spherical Macdonald--Cartier Hecke Polynomials -/

/-- Rank-$1$ Weyl involution $T^m \mapsto T^{-m}$ on `LaurentPolynomial R`. -/
noncomputable def laurentSwap (R : Type*) [CommRing R] :
    LaurentPolynomial R ≃ₐ[R] LaurentPolynomial R :=
  AddMonoidAlgebra.domCongr R R (AddEquiv.neg ℤ)

/-- `laurentSwap` sends `T m` to `T (-m)`. -/
@[simp]
lemma laurentSwap_T (R : Type*) [CommRing R] (m : ℤ) :
    laurentSwap R (LaurentPolynomial.T m) = LaurentPolynomial.T (-m) := by
  rw [laurentSwap, LaurentPolynomial.T, LaurentPolynomial.T, AddMonoidAlgebra.domCongr_single]
  rfl

/-- Canonical $R$-algebra isomorphism `AddMonoidAlgebra R (Fin 1 → ℤ) ≃ₐ[R] LaurentPolynomial R`. -/
noncomputable def rankOneLaurentEquiv (R : Type*) [CommRing R] :
    AddMonoidAlgebra R (Fin 1 → ℤ) ≃ₐ[R] LaurentPolynomial R :=
  AddMonoidAlgebra.domCongr R R (AddEquiv.funUnique (Fin 1) ℤ)

private noncomputable def cartierRankOneTrinomial {R : Type*} [CommRing R] (a b : R) :
    LaurentPolynomial R :=
  LaurentPolynomial.C a * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) +
    LaurentPolynomial.C b

private lemma coeff_cartierRankOneTrinomial {R : Type*} [CommRing R] (a b : R) (m : ℤ) :
    (cartierRankOneTrinomial a b).coeff m =
      if m = 1 then a else if m = -1 then a else if m = 0 then b else 0 := by
  rw [cartierRankOneTrinomial, mul_add, ← LaurentPolynomial.single_eq_C_mul_T,
    ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply]
  rcases eq_or_ne m 1 with rfl | hm1
  · simp
  · rcases eq_or_ne m (-1) with rfl | hmn1
    · simp
    · rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · simp [hm1, hmn1, hm0, Ne.symm hm1, Ne.symm hmn1, Ne.symm hm0]

private lemma laurentSwap_cartierRankOneTrinomial {R : Type*} [CommRing R] (a b : R) :
    laurentSwap R (cartierRankOneTrinomial a b) = cartierRankOneTrinomial a b := by
  ext m
  have hneg : (AddEquiv.neg ℤ).symm m = -m := rfl
  rw [laurentSwap, AddMonoidAlgebra.coeff_domCongr, hneg, coeff_cartierRankOneTrinomial,
    coeff_cartierRankOneTrinomial]
  rcases eq_or_ne m 1 with rfl | hm1
  · simp
  · rcases eq_or_ne m (-1) with rfl | hmn1
    · simp
    · rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hnm1 : -m ≠ 1 := by omega
        have hnmn1 : -m ≠ -1 := by omega
        have hnm0 : -m ≠ 0 := by omega
        simp [hm1, hmn1, hm0, hnm1, hnmn1, hnm0]

/-- Explicit spherical Macdonald--Cartier Hecke polynomial $q(T + T^{-1}) + (q - 1)$ for
quasi-split $U(2)(F_v)$ at an inert prime $q_E = q^2$ (Cartier 1979 §3.3). -/
noncomputable def u2SphericalHeckePoly {R : Type*} [CommRing R] (q : R) : LaurentPolynomial R :=
  LaurentPolynomial.C q * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) +
    LaurentPolynomial.C (q - 1)

/-- Explicit hyperspecial spherical Macdonald--Cartier Hecke polynomial $q^2(T + T^{-1}) + (q - 1)$
for quasi-split $U(3)(F_v)$ on the $(q^3 + 1, q + 1)$-biregular tree at an inert prime. -/
noncomputable def u3SphericalHeckePoly {R : Type*} [CommRing R] (q : R) : LaurentPolynomial R :=
  LaurentPolynomial.C (q ^ 2) * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) +
    LaurentPolynomial.C (q - 1)

/-- Coefficient formula for `u2SphericalHeckePoly`. -/
@[simp]
lemma coeff_u2SphericalHeckePoly {R : Type*} [CommRing R] (q : R) (m : ℤ) :
    (u2SphericalHeckePoly q).coeff m =
      if m = 1 then q else if m = -1 then q else if m = 0 then q - 1 else 0 :=
  coeff_cartierRankOneTrinomial q (q - 1) m

/-- Coefficient formula for `u3SphericalHeckePoly`. -/
@[simp]
lemma coeff_u3SphericalHeckePoly {R : Type*} [CommRing R] (q : R) (m : ℤ) :
    (u3SphericalHeckePoly q).coeff m =
      if m = 1 then q ^ 2 else if m = -1 then q ^ 2 else if m = 0 then q - 1 else 0 :=
  coeff_cartierRankOneTrinomial (q ^ 2) (q - 1) m

/-- Weyl symmetry $P(T^{-1}) = P(T)$ of `u2SphericalHeckePoly`. -/
@[simp]
lemma laurentSwap_u2SphericalHeckePoly {R : Type*} [CommRing R] (q : R) :
    laurentSwap R (u2SphericalHeckePoly q) = u2SphericalHeckePoly q :=
  laurentSwap_cartierRankOneTrinomial q (q - 1)

/-- Weyl symmetry $P(T^{-1}) = P(T)$ of `u3SphericalHeckePoly`. -/
@[simp]
lemma laurentSwap_u3SphericalHeckePoly {R : Type*} [CommRing R] (q : R) :
    laurentSwap R (u3SphericalHeckePoly q) = u3SphericalHeckePoly q :=
  laurentSwap_cartierRankOneTrinomial (q ^ 2) (q - 1)

/-- Trivial spherical character evaluation $P_{U(2)}(q) = q(q + 1)$, matching the coset degree
$|K a_1 K / K|$ on the $(q + 1)$-regular Bruhat--Tits tree of $U(2)(F_v)$. -/
theorem u2SphericalHeckePoly_trivial_deg {R : Type*} [CommRing R] (q : Rˣ) :
    (u2SphericalHeckePoly (q : R)).coeff 1 * (q : R) +
        (u2SphericalHeckePoly (q : R)).coeff 0 +
        (u2SphericalHeckePoly (q : R)).coeff (-1) * ((q⁻¹ : Rˣ) : R) =
      (q : R) * ((q : R) + 1) := by
  simp only [coeff_u2SphericalHeckePoly, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide,
    show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ -1 by decide, Units.mul_inv]
  ring

/-- Trivial spherical character evaluation $P_{U(3)}(q^2) = q(q^3 + 1)$, matching the hyperspecial
coset degree $|K_0 a_1 K_0 / K_0|$ on the $(q^3 + 1, q + 1)$-biregular tree of $U(3)(F_v)$. -/
theorem u3SphericalHeckePoly_trivial_deg {R : Type*} [CommRing R] (q : Rˣ) :
    (u3SphericalHeckePoly (q : R)).coeff 1 * ((q : R) ^ 2) +
        (u3SphericalHeckePoly (q : R)).coeff 0 +
        (u3SphericalHeckePoly (q : R)).coeff (-1) * (((q ^ 2)⁻¹ : Rˣ) : R) =
      (q : R) * ((q : R) ^ 3 + 1) := by
  have hinv : ((q : R) ^ 2) * (((q ^ 2)⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_pow_eq_pow_val, Units.mul_inv]
  simp only [coeff_u3SphericalHeckePoly, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide,
    show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ -1 by decide, hinv]
  ring

private lemma trinomial_pow_support_and_lead {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    (∀ k ∈ ((cartierRankOneTrinomial a b) ^ m).coeff.support, k.natAbs ≤ m) ∧
      ((cartierRankOneTrinomial a b) ^ m).coeff (m : ℤ) = a ^ m := by
  let P := cartierRankOneTrinomial a b
  induction m with
  | zero =>
    simp only [pow_zero]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · by_cases hk0 : k = 0
      · subst hk0
        simp
      · exfalso
        rw [Finsupp.mem_support_iff, coeff_one_eq_zero_of_ne hk0] at hk
        exact hk rfl
    · change (AddMonoidAlgebra.single (0 : ℤ) (1 : R)).coeff 0 = 1
      simp
  | succ m ih =>
    have hstep : ∀ (f : LaurentPolynomial R) (k : ℤ),
        (f * P).coeff k = a * f.coeff (k - 1) + a * f.coeff (k + 1) + b * f.coeff k := by
      intro f k
      have hP : P = AddMonoidAlgebra.single 1 a + AddMonoidAlgebra.single (-1) a +
          AddMonoidAlgebra.single 0 b := by simp [P, cartierRankOneTrinomial, mul_add]
      have hsingle : ∀ (c : ℤ) (r : R),
          (f * AddMonoidAlgebra.single c r).coeff k = r * f.coeff (k - c) := by
        intro c r
        induction f using LaurentPolynomial.induction_on' with
        | add p q hp hq =>
          rw [add_mul, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            Finsupp.add_apply, hp, hq, mul_add]
        | C_mul_T d s =>
          rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
            Finsupp.single_apply]
          by_cases hdc : d + c = k
          · simp [eq_sub_of_add_eq hdc, mul_comm]
          · simp [hdc, show d ≠ k - c from fun heq ↦ hdc (by omega)]
      rw [hP, mul_add, mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply, hsingle 1 a, hsingle (-1) a, hsingle 0 b,
        sub_neg_eq_add, sub_zero]
    rw [pow_succ]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [Finsupp.mem_support_iff, hstep] at hk
      by_contra hgt
      have z1 : (P ^ m).coeff (k - 1) = 0 :=
        Finsupp.notMem_support_iff.mp fun hs ↦ by
          have hb := ih.1 _ hs
          omega
      have z2 : (P ^ m).coeff (k + 1) = 0 :=
        Finsupp.notMem_support_iff.mp fun hs ↦ by
          have hb := ih.1 _ hs
          omega
      have z3 : (P ^ m).coeff k = 0 :=
        Finsupp.notMem_support_iff.mp fun hs ↦ by
          have hb := ih.1 _ hs
          omega
      rw [z1, z2, z3, mul_zero, mul_zero, add_zero, add_zero] at hk
      exact hk rfl
    · rw [hstep]
      have hsub : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      have z2 : (P ^ m).coeff (((m + 1 : ℕ) : ℤ) + 1) = 0 :=
        Finsupp.notMem_support_iff.mp fun hs ↦ by
          have hb := ih.1 _ hs
          omega
      have z3 : (P ^ m).coeff ((m + 1 : ℕ) : ℤ) = 0 :=
        Finsupp.notMem_support_iff.mp fun hs ↦ by
          have hb := ih.1 _ hs
          omega
      rw [hsub, ih.2, z2, z3]
      ring

/-- Pullback of a `laurentSwap`-symmetric Laurent polynomial into `weylInvariantSubalgebra R 1`. -/
noncomputable def liftSymLaurent {R : Type*} [CommRing R] (P : LaurentPolynomial R)
    (hP : laurentSwap R P = P) : weylInvariantSubalgebra R 1 :=
  ⟨(rankOneLaurentEquiv R).symm P, by
    intro σ ε
    have hσ : σ = Equiv.refl (Fin 1) := Subsingleton.elim _ _
    subst hσ
    apply (rankOneLaurentEquiv R).injective
    ext m
    simp only [rankOneLaurentEquiv, weylAlgEquiv, AddMonoidAlgebra.domCongr_symm,
      AddMonoidAlgebra.coeff_domCongr, AddEquiv.symm_symm, AddEquiv.apply_symm_apply]
    rcases Bool.dichotomy (ε 0) with hε | hε
    · have hid : AddEquiv.funUnique (Fin 1) ℤ
          ((signedPermAddEquiv (Equiv.refl (Fin 1)) ε).symm
            ((AddEquiv.funUnique (Fin 1) ℤ).symm m)) = m := by
        change ((signedPermAddEquiv (Equiv.refl (Fin 1)) ε).symm
          ((AddEquiv.funUnique (Fin 1) ℤ).symm m)) 0 = m
        simp [signedPermAddEquiv, hε]
      rw [hid]
    · have hneg : AddEquiv.funUnique (Fin 1) ℤ
          ((signedPermAddEquiv (Equiv.refl (Fin 1)) ε).symm
            ((AddEquiv.funUnique (Fin 1) ℤ).symm m)) = -m := by
        change ((signedPermAddEquiv (Equiv.refl (Fin 1)) ε).symm
          ((AddEquiv.funUnique (Fin 1) ℤ).symm m)) 0 = -m
        simp [signedPermAddEquiv, hε]
      rw [hneg]
      have hswap := congr_arg (fun Q : LaurentPolynomial R ↦ Q.coeff m) hP
      rwa [laurentSwap, AddMonoidAlgebra.coeff_domCongr] at hswap⟩

private lemma rankOneTrinomialPow_support_max {R : Type*} [CommRing R] (a b : R) :
    let F : DomCochar 1 → weylInvariantSubalgebra R 1 := fun mu ↦
      liftSymLaurent ((cartierRankOneTrinomial a b) ^ (mu.1 0).natAbs) (by
        rw [map_pow, laurentSwap_cartierRankOneTrinomial])
    (∀ mu nu, nu ∈ (F mu).1.coeff.support → l1Deg nu ≤ l1Deg mu.1) ∧
      (∀ mu (mu' : DomCochar 1),
        mu'.1 ∈ (F mu).1.coeff.support → l1Deg mu.1 ≤ l1Deg mu'.1 → mu' = mu) ∧
      (∀ mu : DomCochar 1, (F mu).1.coeff mu.1 = a ^ (mu.1 0).natAbs) := by
  intro F
  refine ⟨?_, ?_, ?_⟩
  · intro mu nu hnu
    have htri := (trinomial_pow_support_and_lead a b (mu.1 0).natAbs).1
    rw [Finsupp.mem_support_iff] at hnu
    change ((rankOneLaurentEquiv R).symm _).coeff nu ≠ 0 at hnu
    rw [rankOneLaurentEquiv, AddMonoidAlgebra.domCongr_symm, AddMonoidAlgebra.coeff_domCongr,
      AddEquiv.symm_symm] at hnu
    simpa [l1Deg] using htri (nu 0) (Finsupp.mem_support_iff.mpr hnu)
  · intro mu mu' hsupp hle
    have htri := (trinomial_pow_support_and_lead a b (mu.1 0).natAbs).1
    rw [Finsupp.mem_support_iff] at hsupp
    change ((rankOneLaurentEquiv R).symm _).coeff mu'.1 ≠ 0 at hsupp
    rw [rankOneLaurentEquiv, AddMonoidAlgebra.domCongr_symm, AddMonoidAlgebra.coeff_domCongr,
      AddEquiv.symm_symm] at hsupp
    have hb1 : (mu'.1 0).natAbs ≤ (mu.1 0).natAbs :=
      htri (mu'.1 0) (Finsupp.mem_support_iff.mpr hsupp)
    have hb2 : (mu.1 0).natAbs ≤ (mu'.1 0).natAbs := by simpa [l1Deg] using hle
    apply Subtype.ext
    ext i
    fin_cases i
    change mu'.1 0 = mu.1 0
    have hp1 : 0 ≤ mu.1 0 := mu.2.2 0
    have hp2 : 0 ≤ mu'.1 0 := mu'.2.2 0
    omega
  · intro mu
    have htri := (trinomial_pow_support_and_lead a b (mu.1 0).natAbs).2
    change ((rankOneLaurentEquiv R).symm _).coeff mu.1 = _
    rw [rankOneLaurentEquiv, AddMonoidAlgebra.domCongr_symm, AddMonoidAlgebra.coeff_domCongr,
      AddEquiv.symm_symm]
    have hpos : ((mu.1 0).natAbs : ℤ) = mu.1 0 := Int.natAbs_of_nonneg (mu.2.2 0)
    change ((cartierRankOneTrinomial a b) ^ (mu.1 0).natAbs).coeff (mu.1 0) = _
    rwa [← hpos]

/-- The powers `(u2SphericalHeckePoly (q : R)) ^ m` pulled back to `weylInvariantSubalgebra R 1`
satisfy `IsSatakeTriangular 2 q`. -/
theorem u2SphericalPow_isSatakeTriangular {R : Type*} [CommRing R] (q : Rˣ) :
    IsSatakeTriangular 2 q (fun mu : DomCochar 1 ↦
      liftSymLaurent ((u2SphericalHeckePoly (q : R)) ^ (mu.1 0).natAbs) (by
        rw [map_pow, laurentSwap_u2SphericalHeckePoly])) := by
  have hbase := rankOneTrinomialPow_support_max (q : R) ((q : R) - 1)
  refine ⟨hbase.1, hbase.2.1, fun mu ↦ ?_⟩
  have hlead := hbase.2.2 mu
  have hpos : ((mu.1 0).natAbs : ℤ) = mu.1 0 := Int.natAbs_of_nonneg (mu.2.2 0)
  rw [inertHalfModulusHom_ofAdd_eq_zpow, inertHalfModulusExp_two, ← hpos, zpow_natCast,
    Units.val_pow_eq_pow_val]
  exact hlead

/-- The powers `(u3SphericalHeckePoly (q : R)) ^ m` pulled back to `weylInvariantSubalgebra R 1`
satisfy `IsSatakeTriangular 3 q`. -/
theorem u3SphericalPow_isSatakeTriangular {R : Type*} [CommRing R] (q : Rˣ) :
    IsSatakeTriangular 3 q (fun mu : DomCochar 1 ↦
      liftSymLaurent ((u3SphericalHeckePoly (q : R)) ^ (mu.1 0).natAbs) (by
        rw [map_pow, laurentSwap_u3SphericalHeckePoly])) := by
  have hbase := rankOneTrinomialPow_support_max ((q : R) ^ 2) ((q : R) - 1)
  refine ⟨hbase.1, hbase.2.1, fun mu ↦ ?_⟩
  have hlead := hbase.2.2 mu
  have hpos : ((mu.1 0).natAbs : ℤ) = mu.1 0 := Int.natAbs_of_nonneg (mu.2.2 0)
  have hexp : 2 * mu.1 0 = ((2 * (mu.1 0).natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, hpos]
  rw [inertHalfModulusHom_ofAdd_eq_zpow, inertHalfModulusExp_three, hexp, zpow_natCast,
    Units.val_pow_eq_pow_val, pow_mul]
  exact hlead

/-- Polynomial-power $R$-basis of `weylInvariantSubalgebra R 1` generated by
`u2SphericalHeckePoly (q : R)` for $q \in R^\times$. -/
noncomputable def u2SphericalPowBasis {R : Type*} [CommRing R] (q : Rˣ) :
    Module.Basis (DomCochar 1) R (weylInvariantSubalgebra R 1) :=
  satakeTriangularBasis (u2SphericalPow_isSatakeTriangular q)

/-- Polynomial-power $R$-basis of `weylInvariantSubalgebra R 1` generated by
`u3SphericalHeckePoly (q : R)` for $q \in R^\times$. -/
noncomputable def u3SphericalPowBasis {R : Type*} [CommRing R] (q : Rˣ) :
    Module.Basis (DomCochar 1) R (weylInvariantSubalgebra R 1) :=
  satakeTriangularBasis (u3SphericalPow_isSatakeTriangular q)

/-! ### Part 4: Concrete $\mathbb{Z}[1/p]$ Witnesses and Non-Unit Sharpness Counterexamples -/

/-- Invertible residue parameter $q = 3$ in $\mathbb{Z}[1/3] =
\mathrm{Localization.Away}\,(3 : \mathbb{Z})$. -/
noncomputable def awayThreeUnit : (Localization.Away (3 : ℤ))ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (3 : ℤ) (S := Localization.Away (3 : ℤ))).unit

/-- Invertible residue parameter $q = 5$ in $\mathbb{Z}[1/5] =
\mathrm{Localization.Away}\,(5 : \mathbb{Z})$. -/
noncomputable def awayFiveUnit : (Localization.Away (5 : ℤ))ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (5 : ℤ) (S := Localization.Away (5 : ℤ))).unit

/-- Concrete $U(2)$ spherical Hecke basis over $\mathbb{Z}[1/3]$ at $q = 3$. -/
noncomputable def witnessU2AwayThreeBasis :
    Module.Basis (DomCochar 1) (Localization.Away (3 : ℤ))
      (weylInvariantSubalgebra (Localization.Away (3 : ℤ)) 1) :=
  u2SphericalPowBasis awayThreeUnit

/-- Concrete $U(3)$ spherical Hecke basis over $\mathbb{Z}[1/5]$ at $q = 5$. -/
noncomputable def witnessU3AwayFiveBasis :
    Module.Basis (DomCochar 1) (Localization.Away (5 : ℤ))
      (weylInvariantSubalgebra (Localization.Away (5 : ℤ)) 1) :=
  u3SphericalPowBasis awayFiveUnit

/-- Concrete $U(4)$ Satake basis over $\mathbb{Z}[1/3]$ at $q = 3$. -/
noncomputable def witnessU4AwayThreeBasis :
    Module.Basis (DomCochar 2) (Localization.Away (3 : ℤ))
      (weylInvariantSubalgebra (Localization.Away (3 : ℤ)) 2) :=
  satakeTriangularBasis (n := 4) (q := awayThreeUnit)
    (isSatakeTriangular_canonicalSatakeFamily 4 awayThreeUnit)

/-- Concrete $U(4)$ Satake basis over $\mathbb{Z}[1/5]$ at $q = 5$. -/
noncomputable def witnessU4AwayFiveBasis :
    Module.Basis (DomCochar 2) (Localization.Away (5 : ℤ))
      (weylInvariantSubalgebra (Localization.Away (5 : ℤ)) 2) :=
  satakeTriangularBasis (n := 4) (q := awayFiveUnit)
    (isSatakeTriangular_canonicalSatakeFamily 4 awayFiveUnit)

/-- Explicit concrete ground witness over $\mathbb{Z}[1/3]$ for `IsDominant` (`![3, 1]`) and
`IsSatakeTriangular` (`U(2)` at `q = 3`). -/
theorem witness_isDominant_and_triangular_awayThree :
    IsDominant (![3, 1] : Fin 2 → ℤ) ∧
      IsSatakeTriangular 2 awayThreeUnit (fun mu : DomCochar 1 ↦
        liftSymLaurent
          ((u2SphericalHeckePoly (awayThreeUnit : Localization.Away (3 : ℤ))) ^ (mu.1 0).natAbs)
          (by rw [map_pow, laurentSwap_u2SphericalHeckePoly])) :=
  ⟨⟨by decide, by decide⟩, u2SphericalPow_isSatakeTriangular awayThreeUnit⟩

/-- Explicit concrete ground witness over $\mathbb{Z}[1/5]$ for `IsDominant` (`![5, 2, 0]`) and
`IsSatakeTriangular` (`U(3)` at `q = 5`). -/
theorem witness_isDominant_and_triangular_awayFive :
    IsDominant (![5, 2, 0] : Fin 3 → ℤ) ∧
      IsSatakeTriangular 3 awayFiveUnit (fun mu : DomCochar 1 ↦
        liftSymLaurent
          ((u3SphericalHeckePoly (awayFiveUnit : Localization.Away (5 : ℤ))) ^ (mu.1 0).natAbs)
          (by rw [map_pow, laurentSwap_u3SphericalHeckePoly])) :=
  ⟨⟨by decide, by decide⟩, u3SphericalPow_isSatakeTriangular awayFiveUnit⟩

private noncomputable def constLaurentSubalgebra (R : Type*) [CommRing R] :
    Subalgebra R (LaurentPolynomial R) :=
  (Algebra.ofId R (LaurentPolynomial R)).range

private lemma coeff_eq_zero_of_mem_constLaurentSubalgebra {R : Type*} [CommRing R]
    {f : LaurentPolynomial R} (hf : f ∈ constLaurentSubalgebra R) {m : ℤ} (hm : m ≠ 0) :
    f.coeff m = 0 := by
  rcases hf with ⟨c, rfl⟩
  change (LaurentPolynomial.C c).coeff m = 0
  simp [hm]

private lemma dvd_coeff_of_mem_adjoin_int_poly {P : LaurentPolynomial ℤ} {d : ℤ}
    (hd1 : d ∣ P.coeff 1) (hdn1 : d ∣ P.coeff (-1))
    (hrest : ∀ m : ℤ, m ≠ 1 → m ≠ -1 → m ≠ 0 → P.coeff m = 0) :
    ∀ f ∈ Algebra.adjoin ℤ ({P} : Set (LaurentPolynomial ℤ)), d ∣ f.coeff 1 := by
  let S : Subalgebra ℤ (LaurentPolynomial ℤ) :=
    { carrier := {g | ∀ m : ℤ, m ≠ 0 → d ∣ g.coeff m}
      mul_mem' := by
        intro g₁ g₂ hg₁ hg₂ m hm
        rw [AddMonoidAlgebra.mul_def, AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply]
        refine Finset.dvd_sum fun a _ ↦ ?_
        dsimp only
        rw [AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply]
        refine Finset.dvd_sum fun b _ ↦ ?_
        dsimp only
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hab : a + b = m
        · simp only [hab, ↓reduceIte]
          by_cases ha0 : a = 0
          · exact dvd_mul_of_dvd_right (hg₂ b (by omega)) _
          · exact dvd_mul_of_dvd_left (hg₁ a ha0) _
        · simp [hab]
      one_mem' := fun m hm ↦ by
        rw [coeff_one_eq_zero_of_ne hm]
        exact dvd_zero d
      add_mem' := by
        intro g₁ g₂ hg₁ hg₂ m hm
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact dvd_add (hg₁ m hm) (hg₂ m hm)
      zero_mem' := fun _ _ ↦ by simp
      algebraMap_mem' := fun c m hm ↦ by
        rw [← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply]
        have hm' : m ≠ 0 := hm
        simp [hm'] }
  have hle : Algebra.adjoin ℤ ({P} : Set (LaurentPolynomial ℤ)) ≤ S := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    change ∀ m : ℤ, m ≠ 0 → d ∣ P.coeff m
    intro m hm0
    rcases eq_or_ne m 1 with rfl | hm1
    · exact hd1
    · rcases eq_or_ne m (-1) with rfl | hmn1
      · exact hdn1
      · rw [hrest m hm1 hmn1 hm0]
        exact dvd_zero d
  intro f hf
  have hfS : f ∈ S := hle hf
  exact hfS 1 (by decide)

/-- **Sharpness counterexample over $\mathbb{Z}$ for $U(2)$ at non-unit $q = 2$**: $T + T^{-1}$ is
invariant under `laurentSwap ℤ`, yet lies outside $\mathbb{Z}[P_{U(2), 2}]$. -/
theorem not_mem_adjoin_u2SphericalHeckePoly_int_two :
    laurentSwap ℤ (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) =
        LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) ∧
      LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) ∉
        Algebra.adjoin ℤ ({u2SphericalHeckePoly (2 : ℤ)} : Set (LaurentPolynomial ℤ)) := by
  refine ⟨by rw [map_add, laurentSwap_T, laurentSwap_T, neg_neg, add_comm], fun hmem ↦ ?_⟩
  have hdvd : (2 : ℤ) ∣ (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)).coeff 1 :=
    dvd_coeff_of_mem_adjoin_int_poly (by simp) (by simp)
      (fun m hm1 hmn1 hm0 ↦ by simp [hm1, hmn1, hm0]) _ hmem
  have hc1 : (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1 : ℤ) :
      LaurentPolynomial ℤ).coeff 1 = 1 := by simp
  rw [hc1] at hdvd
  omega

/-- **Sharpness counterexample over $\mathbb{Z}$ for $U(3)$ at non-unit $q = 2$**: $T + T^{-1}$
lies outside $\mathbb{Z}[P_{U(3), 2}]$ because $4 \mid f_1$ for all $f \in
\mathbb{Z}[P_{U(3), 2}]$. -/
theorem not_mem_adjoin_u3SphericalHeckePoly_int_two :
    LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) ∉
      Algebra.adjoin ℤ ({u3SphericalHeckePoly (2 : ℤ)} : Set (LaurentPolynomial ℤ)) := by
  intro hmem
  have hdvd : (4 : ℤ) ∣ (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)).coeff 1 :=
    dvd_coeff_of_mem_adjoin_int_poly (by simp) (by simp)
      (fun m hm1 hmn1 hm0 ↦ by simp [hm1, hmn1, hm0]) _ hmem
  have hc1 : (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1 : ℤ) :
      LaurentPolynomial ℤ).coeff 1 = 1 := by simp
  rw [hc1] at hdvd
  omega

/-- **Modular sharpness counterexample in $\mathbb{Z}/p\mathbb{Z}$ at $q = 0$**: for $p > 1$, both
$P_{U(2), 0}$ and $P_{U(3), 0}$ have zero $T^1$-coefficient and fail to generate $T + T^{-1}$. -/
theorem not_mem_adjoin_u2SphericalHeckePoly_zmod_zero (p : ℕ) (hp : 1 < p) :
    (u2SphericalHeckePoly (0 : ZMod p)).coeff 1 = 0 ∧
      (u3SphericalHeckePoly (0 : ZMod p)).coeff 1 = 0 ∧
      LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) ∉
        Algebra.adjoin (ZMod p)
          ({u2SphericalHeckePoly (0 : ZMod p)} : Set (LaurentPolynomial (ZMod p))) := by
  refine ⟨by simp, by simp, fun hmem ↦ ?_⟩
  have hle : Algebra.adjoin (ZMod p)
      ({u2SphericalHeckePoly (0 : ZMod p)} : Set (LaurentPolynomial (ZMod p))) ≤
        constLaurentSubalgebra (ZMod p) := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    refine ⟨-1, ?_⟩
    ext m
    change (LaurentPolynomial.C (-1 : ZMod p)).coeff m = (u2SphericalHeckePoly (0 : ZMod p)).coeff m
    rw [LaurentPolynomial.C_apply, coeff_u2SphericalHeckePoly]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rcases eq_or_ne m 1 with rfl | hm1
      · simp
      · rcases eq_or_ne m (-1) with rfl | hmn1
        · simp
        · simp [hm0, hm1, hmn1]
  have hc0 := coeff_eq_zero_of_mem_constLaurentSubalgebra (hle hmem) (show (1 : ℤ) ≠ 0 by decide)
  have hc1 : (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
      LaurentPolynomial (ZMod p)).coeff 1 = 1 := by simp
  rw [hc1] at hc0
  have hnt : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (ne_of_gt hp)
  exact one_ne_zero hc0

/-- **General-rank integral sharpness counterexample ($n \ge 2$, non-unit $q = 2$)**:
scaling `orbitBasisElem` by $2^{\mathrm{inertHalfModulusExp}(n, \mu)}$ fails to span
`weylInvariantSubalgebra ℤ (n / 2)`. -/
theorem generalRank_int_satake_span_ne_top (n : ℕ) (hn : 2 ≤ n) :
    let B : DomCochar (n / 2) → weylInvariantSubalgebra ℤ (n / 2) := fun mu ↦
      ((2 : ℤ) ^ (inertHalfModulusExp n mu.1).natAbs) • orbitBasisElem ℤ mu
    Submodule.span ℤ (Set.range B) ≠ ⊤ := by
  intro B htop
  let mu₁ : DomCochar (n / 2) :=
    ⟨fun k ↦ if (k : ℕ) = 0 then 1 else 0, by
      refine ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩
      · by_cases hi : (i : ℕ) = 0
        · by_cases hj : (j : ℕ) = 0
          · simp [hi, hj]
          · simp [hi, hj]
        · have hj : (j : ℕ) ≠ 0 := by
            have hle : (i : ℕ) ≤ (j : ℕ) := hij
            omega
          simp [hi, hj]
      · by_cases hk : (k : ℕ) = 0
        · simp [hk]
        · simp [hk]⟩
  have hmem : orbitBasisElem ℤ mu₁ ∈ Submodule.span ℤ (Set.range B) := by
    rw [htop]
    trivial
  have hdvd_sub : ∀ g ∈ Submodule.span ℤ (Set.range B), (2 : ℤ) ∣ g.1.coeff mu₁.1 := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨mu, rfl⟩
      simp only [B, Subalgebra.coe_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        smul_eq_mul, coeff_orbitBasisElem_dom]
      by_cases heq : mu₁ = mu
      · subst heq
        simp only [↓reduceIte, mul_one]
        have hexp : inertHalfModulusExp n mu₁.1 = (n : ℤ) - 1 :=
          inertHalfModulusExp_single_zero n hn
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show (inertHalfModulusExp n mu₁.1).natAbs ≠
          0 by
            rw [hexp]
            omega)
        rw [ht, pow_succ']
        exact dvd_mul_right 2 _
      · simp [heq]
    · simp
    · intro x y _ _ hx hy
      rw [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact dvd_add hx hy
    · intro c x _ hx
      rw [Subalgebra.coe_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_of_dvd_right hx c
  have hdvd1 := hdvd_sub (orbitBasisElem ℤ mu₁) hmem
  simp only [coeff_orbitBasisElem_dom, ↓reduceIte] at hdvd1
  omega

end UnramifiedUnitarySatake.DominantSatakeBasis

end
