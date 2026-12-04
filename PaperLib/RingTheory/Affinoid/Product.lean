module

public import Mathlib.RingTheory.Spectrum.Maximal.Topology
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import TauCeti.RingTheory.Affinoid.QuotientNorm
public import TauCeti.RingTheory.Affinoid.Subdomain.Basic
public import TauCeti.RingTheory.Affinoid.SupSeminorm
public import TauCeti.RingTheory.Huber.Reduction
public import TauCeti.RingTheory.Idempotents.Connected.Components

import PaperLib.RingTheory.Huber.CanonicalReduction.Basic
import PaperLib.RingTheory.Huber.CanonicalReduction.Henselian
import PaperLib.RingTheory.Huber.Prod
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UniversalProperty
import TauCeti.Topology.NoetherianSpace.ConnectedComponents

/-!
# Finite Products and Connected-Component Decompositions of Affinoid Algebras

This module develops binary and finite indexed products of affinoid algebras, the maximal-spectrum
coproduct decomposition and clopen subdomain representability of coordinate projections, and the
canonical finite connected-component decomposition of affinoid algebras (together with Henselian
idempotent connectedness comparison with `Huber.CanonicalReduction A`) over a complete nontrivially
normed ultrametric field `K`.

## Main declarations

- `MaximalSpectrum.prodEquiv`, `TauCeti.pointNorm_prod_inl`, `TauCeti.pointNorm_prod_inr`,
  `TauCeti.isCompl_setOf_pointNorm_fst_snd`, `TauCeti.isClopen_setOf_pointNorm_fst`,
  `TauCeti.isClopen_setOf_pointNorm_snd`, `TauCeti.supSeminorm_prod`, `TauCeti.supSeminorm_pi`,
  `TauCeti.supSeminorm_pi_of_nonempty`: maximal-spectrum coproduct equivalence on `R × S`,
  complementary clopen Zariski loci of the orthogonal idempotents `(1, 0)` and `(0, 1)`, and
  supremum-seminorm formulas on binary and finite indexed products.
- `TauCeti.IsAffinoidAlgebra.prod`, `TauCeti.IsAffinoidAlgebra.pi`,
  `TauCeti.IsAffinoidAlgebra.maximalSpectrumComap_fst_eq_prodEquiv_inl`,
  `TauCeti.IsAffinoidAlgebra.maximalSpectrumComap_snd_eq_prodEquiv_inr`,
  `TauCeti.IsAffinoidAlgebra.supSeminorm_algEquiv`,
  `TauCeti.IsAffinoidAlgebra.isAffinoidSubdomainMap_fst`,
  `TauCeti.IsAffinoidAlgebra.isAffinoidSubdomainMap_snd`,
  `TauCeti.IsAffinoidAlgebra.range_maximalSpectrumComap_fst`,
  `TauCeti.IsAffinoidAlgebra.range_maximalSpectrumComap_snd`: closure of affinoid algebras under
  binary and finite indexed products and clopen affinoid subdomain representability of projections.
- `TauCeti.IsAffinoidAlgebra.finite_connectedComponents_primeSpectrum`,
  `TauCeti.IsAffinoidAlgebra.discreteTopology_connectedComponents_primeSpectrum`,
  `TauCeti.IsAffinoidAlgebra.connectedComponentsIdeal_eq_span`,
  `TauCeti.IsAffinoidAlgebra.isAffinoidAlgebra_connectedComponentsQuotient`,
  `TauCeti.IsAffinoidAlgebra.connectedSpace_primeSpectrum_connectedComponentsQuotient`,
  `TauCeti.IsAffinoidAlgebra.completeOrthogonalIdempotents_connectedComponentsIdempotent`,
  `TauCeti.IsAffinoidAlgebra.connectedComponentsAlgEquiv`,
  `TauCeti.IsAffinoidAlgebra.connectedComponentsContinuousAlgEquiv`,
  `TauCeti.IsAffinoidAlgebra.not_connectedSpace_primeSpectrum_prod_self`,
  `TauCeti.IsAffinoidAlgebra.connectedSpace_primeSpectrum_iff_canonicalReduction`:
  connected-component decomposition of affinoid algebras, nontrivial disconnected witness `K × K`,
  and Henselian idempotent connectedness comparison with `Huber.CanonicalReduction A`.
-/

@[expose] public section

open Filter Topology _root_.MvPowerSeries

namespace MaximalSpectrum

section Prod

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem isMaximal_of_isMaximal_prod_top {I : Ideal R}
    (h : (I.prod (⊤ : Ideal S)).IsMaximal) : I.IsMaximal := by
  have hmap := Ideal.map_eq_top_or_isMaximal_of_surjective (RingHom.fst R S) Prod.fst_surjective h
  rw [Ideal.map_fst_prod] at hmap
  exact hmap.resolve_left fun htop ↦ h.ne_top (by rw [htop, Ideal.prod_top_top])

private theorem isMaximal_of_isMaximal_top_prod {J : Ideal S}
    (h : ((⊤ : Ideal R).prod J).IsMaximal) : J.IsMaximal := by
  have hmap := Ideal.map_eq_top_or_isMaximal_of_surjective (RingHom.snd R S) Prod.snd_surjective h
  rw [Ideal.map_snd_prod] at hmap
  exact hmap.resolve_left fun htop ↦ h.ne_top (by rw [htop, Ideal.prod_top_top])

variable (R S) in
/-- Canonical bijection `MaximalSpectrum R ⊕ MaximalSpectrum S ≃ MaximalSpectrum (R × S)` sending
`Sum.inl x` to `x.asIdeal × S` and `Sum.inr y` to `R × y.asIdeal`. -/
noncomputable def prodEquiv : MaximalSpectrum R ⊕ MaximalSpectrum S ≃ MaximalSpectrum (R × S) :=
  Equiv.ofBijective
    (fun s ↦ match s with
      | Sum.inl x =>
        ⟨x.asIdeal.prod ⊤, by
          rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
          exact MulEquiv.isField
            ((Ideal.Quotient.maximal_ideal_iff_isField_quotient x.asIdeal).mp x.isMaximal)
            (((RingEquiv.prodZeroRing (R ⧸ x.asIdeal) (S ⧸ (⊤ : Ideal S))).trans
              (Ideal.quotientProdEquiv x.asIdeal (⊤ : Ideal S)).symm).symm.toMulEquiv)⟩
      | Sum.inr y =>
        ⟨Ideal.prod ⊤ y.asIdeal, by
          rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
          exact MulEquiv.isField
            ((Ideal.Quotient.maximal_ideal_iff_isField_quotient y.asIdeal).mp y.isMaximal)
            (((RingEquiv.zeroRingProd (S ⧸ y.asIdeal) (R ⧸ (⊤ : Ideal R))).trans
              (Ideal.quotientProdEquiv (⊤ : Ideal R) y.asIdeal).symm).symm.toMulEquiv)⟩)
    (by
      refine ⟨?_, fun z ↦ ?_⟩
      · rintro (x | y) (x' | y') h <;> simp only [MaximalSpectrum.mk.injEq, Ideal.prod_inj] at h
        · exact congrArg Sum.inl (MaximalSpectrum.ext h.1)
        · exact False.elim (x.isMaximal.ne_top h.1)
        · exact False.elim (y.isMaximal.ne_top h.2)
        · exact congrArg Sum.inr (MaximalSpectrum.ext h.2)
      · rcases (Ideal.ideal_prod_prime z.asIdeal).mp z.isMaximal.isPrime with
          ⟨p, _, hp⟩ | ⟨q, _, hq⟩
        · exact ⟨Sum.inl ⟨p, isMaximal_of_isMaximal_prod_top (S := S) (hp ▸ z.isMaximal)⟩,
            MaximalSpectrum.ext hp.symm⟩
        · exact ⟨Sum.inr ⟨q, isMaximal_of_isMaximal_top_prod (R := R) (hq ▸ z.isMaximal)⟩,
            MaximalSpectrum.ext hq.symm⟩)

/-- The maximal ideal corresponding to `prodEquiv R S (Sum.inl x)` is `x.asIdeal × ⊤`. -/
@[simp, grind =]
theorem prodEquiv_inl_asIdeal (x : MaximalSpectrum R) :
    (prodEquiv R S (Sum.inl x)).asIdeal = x.asIdeal.prod ⊤ := rfl

/-- The maximal ideal corresponding to `prodEquiv R S (Sum.inr y)` is `⊤ × y.asIdeal`. -/
@[simp, grind =]
theorem prodEquiv_inr_asIdeal (y : MaximalSpectrum S) :
    (prodEquiv R S (Sum.inr y)).asIdeal = Ideal.prod ⊤ y.asIdeal := rfl

/-- Characterization of when `(prodEquiv R S).symm z = Sum.inl x` in terms of ideals. -/
theorem prodEquiv_symm_eq_inl_iff {z : MaximalSpectrum (R × S)} {x : MaximalSpectrum R} :
    (prodEquiv R S).symm z = Sum.inl x ↔ z.asIdeal = x.asIdeal.prod ⊤ := by
  rw [Equiv.symm_apply_eq, MaximalSpectrum.ext_iff, prodEquiv_inl_asIdeal]

/-- Characterization of when `(prodEquiv R S).symm z = Sum.inr y` in terms of ideals. -/
theorem prodEquiv_symm_eq_inr_iff {z : MaximalSpectrum (R × S)} {y : MaximalSpectrum S} :
    (prodEquiv R S).symm z = Sum.inr y ↔ z.asIdeal = Ideal.prod ⊤ y.asIdeal := by
  rw [Equiv.symm_apply_eq, MaximalSpectrum.ext_iff, prodEquiv_inr_asIdeal]

end Prod

end MaximalSpectrum

namespace TauCeti

section PointNormProd

variable {K : Type*} [NontriviallyNormedField K]
  {A B : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

private theorem pointNorm_eq_of_ker_comp {C D : Type*} [CommRing C] [Algebra K C] [CommRing D]
    [Algebra K D] (π : C →ₐ[K] D) (z : MaximalSpectrum C) (x : MaximalSpectrum D)
    (hker : z.asIdeal ≤ RingHom.ker ((Ideal.Quotient.mkₐ K x.asIdeal).comp π)) (c : C) :
    pointNorm K z c = pointNorm K x (π c) := by
  let _ := Ideal.Quotient.field x.asIdeal
  rw [pointNorm_eq_spectralNorm hker, AlgHom.comp_apply,
    pointNorm_eq_spectralNorm (x := x) (ψ := Ideal.Quotient.mkₐ K x.asIdeal)
      (Ideal.Quotient.mkₐ_ker K x.asIdeal).ge]

/-- Evaluating the point norm of `p ∈ A × B` at `prodEquiv A B (Sum.inl x)` gives `|p.1(x)|`. -/
@[simp, grind =]
theorem pointNorm_prod_inl (x : MaximalSpectrum A) (p : A × B) :
    pointNorm K (MaximalSpectrum.prodEquiv A B (Sum.inl x)) p = pointNorm K x p.1 :=
  pointNorm_eq_of_ker_comp (AlgHom.fst K A B) _ x
    (by rintro ⟨a, _⟩ hab; rw [MaximalSpectrum.prodEquiv_inl_asIdeal, Ideal.mem_prod] at hab
        simp [Ideal.Quotient.eq_zero_iff_mem.mpr hab.1]) p

/-- Evaluating the point norm of `p ∈ A × B` at `prodEquiv A B (Sum.inr y)` gives `|p.2(y)|`. -/
@[simp, grind =]
theorem pointNorm_prod_inr (y : MaximalSpectrum B) (p : A × B) :
    pointNorm K (MaximalSpectrum.prodEquiv A B (Sum.inr y)) p = pointNorm K y p.2 :=
  pointNorm_eq_of_ker_comp (AlgHom.snd K A B) _ y
    (by rintro ⟨_, b⟩ hab; rw [MaximalSpectrum.prodEquiv_inr_asIdeal, Ideal.mem_prod] at hab
        simp [Ideal.Quotient.eq_zero_iff_mem.mpr hab.2]) p

private theorem setOf_pointNorm_fst_eq_preimage :
    {z : MaximalSpectrum (A × B) | pointNorm K z (1, 0) = 1} =
      MaximalSpectrum.toPrimeSpectrum ⁻¹'
        (PrimeSpectrum.basicOpen ((1, 0) : A × B) : Set (PrimeSpectrum (A × B))) := by
  ext z
  obtain ⟨x | y, rfl⟩ := (MaximalSpectrum.prodEquiv A B).surjective z
  · simp only [Set.mem_ofPred_eq, pointNorm_prod_inl, pointNorm_one, Set.mem_preimage,
      SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, MaximalSpectrum.toPrimeSpectrum,
      MaximalSpectrum.prodEquiv_inl_asIdeal, Ideal.mem_prod, Submodule.mem_top, and_true, true_iff]
    exact fun h1 ↦ x.isMaximal.ne_top (x.asIdeal.eq_top_of_isUnit_mem h1 isUnit_one)
  · simp [MaximalSpectrum.toPrimeSpectrum]

private theorem setOf_pointNorm_snd_eq_preimage :
    {z : MaximalSpectrum (A × B) | pointNorm K z (0, 1) = 1} =
      MaximalSpectrum.toPrimeSpectrum ⁻¹'
        (PrimeSpectrum.basicOpen ((0, 1) : A × B) : Set (PrimeSpectrum (A × B))) := by
  ext z
  obtain ⟨x | y, rfl⟩ := (MaximalSpectrum.prodEquiv A B).surjective z
  · simp [MaximalSpectrum.toPrimeSpectrum]
  · simp only [Set.mem_ofPred_eq, pointNorm_prod_inr, pointNorm_one, Set.mem_preimage,
      SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, MaximalSpectrum.toPrimeSpectrum,
      MaximalSpectrum.prodEquiv_inr_asIdeal, Ideal.mem_prod, Submodule.mem_top, true_and, true_iff]
    exact fun h1 ↦ y.isMaximal.ne_top (y.asIdeal.eq_top_of_isUnit_mem h1 isUnit_one)

/-- On `MaximalSpectrum (A × B)`, the loci `{z | |(1, 0)(z)| = 1}` and `{z | |(0, 1)(z)| = 1}` are
complementary subsets. -/
theorem isCompl_setOf_pointNorm_fst_snd :
    IsCompl {z : MaximalSpectrum (A × B) | pointNorm K z (1, 0) = 1}
      {z : MaximalSpectrum (A × B) | pointNorm K z (0, 1) = 1} := by
  refine IsCompl.of_le (fun z ⟨hz1, hz2⟩ ↦ ?_) (fun z _ ↦ ?_)
  · obtain ⟨x | y, rfl⟩ := (MaximalSpectrum.prodEquiv A B).surjective z
    · simp at hz2
    · simp at hz1
  · obtain ⟨x | y, rfl⟩ := (MaximalSpectrum.prodEquiv A B).surjective z
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)

/-- The subset `{z : MaximalSpectrum (A × B) | |(1, 0)(z)| = 1}` is clopen in the Zariski topology
on `MaximalSpectrum (A × B)`. -/
theorem isClopen_setOf_pointNorm_fst :
    IsClopen {z : MaximalSpectrum (A × B) | pointNorm K z (1, 0) = 1} := by
  have hopen1 : IsOpen {z : MaximalSpectrum (A × B) | pointNorm K z (1, 0) = 1} := by
    rw [setOf_pointNorm_fst_eq_preimage (K := K)]
    exact PrimeSpectrum.isOpen_basicOpen.preimage MaximalSpectrum.toPrimeSpectrum_continuous
  have hopen2 : IsOpen {z : MaximalSpectrum (A × B) | pointNorm K z (0, 1) = 1} := by
    rw [setOf_pointNorm_snd_eq_preimage (K := K)]
    exact PrimeSpectrum.isOpen_basicOpen.preimage MaximalSpectrum.toPrimeSpectrum_continuous
  refine ⟨isOpen_compl_iff.mp ?_, hopen1⟩
  rw [(isCompl_setOf_pointNorm_fst_snd (K := K) (A := A) (B := B)).compl_eq]
  exact hopen2

/-- The subset `{z : MaximalSpectrum (A × B) | |(0, 1)(z)| = 1}` is clopen in the Zariski topology
on `MaximalSpectrum (A × B)`. -/
theorem isClopen_setOf_pointNorm_snd :
    IsClopen {z : MaximalSpectrum (A × B) | pointNorm K z (0, 1) = 1} := by
  rw [← (isCompl_setOf_pointNorm_fst_snd (K := K) (A := A) (B := B)).compl_eq]
  exact (isClopen_setOf_pointNorm_fst (K := K) (A := A) (B := B)).compl

end PointNormProd

namespace IsAffinoidAlgebra

section Products

universe u v w

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

private def finProdEquiv {n : ℕ} (B : Fin (n + 1) → Type v) [∀ j, CommRing (B j)]
    [∀ j, Algebra K (B j)] : (B 0 × ∀ j : Fin n, B j.succ) ≃ₐ[K] ∀ j : Fin (n + 1), B j :=
  { Fin.consEquiv B with
    map_mul' := fun _ _ ↦ by ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
    map_add' := fun _ _ ↦ by ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
    commutes' := fun _ ↦ by ext j; exact Fin.cases rfl (fun _ ↦ rfl) j }

/-- The binary Cartesian product `A × B` of two affinoid `K`-algebras is an affinoid `K`-algebra,
constructed via a joint restricted power-series presentation sending an auxiliary variable `Z` to
the orthogonal idempotent `(1, 0)`. -/
theorem prod {A : Type v} {B : Type w} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) :
    IsAffinoidAlgebra K (A × B) := by
  let _ : NormedCommRing A := hA.residueNormedCommRing
  let _ : NormedAlgebra K A := hA.residueNormedAlgebra
  have _ : IsUltrametricDist A := hA.isUltrametricDist_residueNormedCommRing
  have _ : CompleteSpace A := hA.completeSpace_residueNormedCommRing
  let _ : NormedCommRing B := hB.residueNormedCommRing
  let _ : NormedAlgebra K B := hB.residueNormedAlgebra
  have _ : IsUltrametricDist B := hB.isUltrametricDist_residueNormedCommRing
  have _ : CompleteSpace B := hB.completeSpace_residueNormedCommRing
  obtain ⟨m, α, hα⟩ := (isAffinoidAlgebra_iff K A).mp hA
  obtain ⟨n, β, hβ⟩ := (isAffinoidAlgebra_iff K B).mp hB
  have _ := (isAffinoidAlgebra_tate (K := K) (σ := Fin m)).isNoetherianRing
  have _ := (isAffinoidAlgebra_tate (K := K) (σ := Fin n)).isNoetherianRing
  let eIdx : Fin m ⊕ Fin n ⊕ Unit ≃ Fin (m + n + 1) :=
    ((Equiv.sumAssoc (Fin m) (Fin n) Unit).symm.trans
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl Unit))).trans
      ((Equiv.sumCongr (Equiv.refl (Fin (m + n))) finOneEquiv.symm).trans finSumFinEquiv)
  let b : Fin (m + n + 1) → A × B := fun j ↦
    match eIdx.symm j with
    | Sum.inl r => (α ⟨X r, isRestricted_X _ r⟩, 0)
    | Sum.inr (Sum.inl s) => (0, β ⟨X s, isRestricted_X _ s⟩)
    | Sum.inr (Sum.inr ()) => (1, 0)
  have hb (j : Fin (m + n + 1)) : Huber.IsPowerBounded (b j) := by
    dsimp only [b]; rcases eIdx.symm j with r | (s | ⟨⟩)
    · exact Huber.isPowerBounded_prod_iff.mpr
        ⟨hA.isPowerBounded_map α (TauCeti.MvPowerSeries.isPowerBounded_X r),
          Huber.isPowerBounded_zero⟩
    · exact Huber.isPowerBounded_prod_iff.mpr
        ⟨Huber.isPowerBounded_zero,
          hB.isPowerBounded_map β (TauCeti.MvPowerSeries.isPowerBounded_X s)⟩
    · exact Huber.isPowerBounded_prod_iff.mpr ⟨Huber.isPowerBounded_one, Huber.isPowerBounded_zero⟩
  have hφ0 : Continuous (algebraMap K (A × B)) := continuous_algebraMap K (A × B)
  let Φ : IsRestricted.subring (R := K) (fun _ : Fin (m + n + 1) ↦ 1) →ₐ[K] A × B :=
    { TauCeti.MvPowerSeries.restrictedLift hφ0 hb with
      commutes' := TauCeti.MvPowerSeries.restrictedLift_algebraMap hφ0 hb }
  refine (isAffinoidAlgebra_iff K (A × B)).mpr ⟨m + n + 1, Φ, fun ⟨a, b_el⟩ ↦ ?_⟩
  obtain ⟨fa, rfl⟩ := hα a; obtain ⟨fb, rfl⟩ := hβ b_el
  let ιX := TauCeti.MvPowerSeries.restrictedRename (R := K) (fun r : Fin m ↦ eIdx (Sum.inl r))
  let ιY := TauCeti.MvPowerSeries.restrictedRename (R := K)
    (fun s : Fin n ↦ eIdx (Sum.inr (Sum.inl s)))
  let Z : IsRestricted.subring (R := K) (fun _ : Fin (m + n + 1) ↦ 1) :=
    ⟨X (eIdx (Sum.inr (Sum.inr ()))), isRestricted_X _ _⟩
  have hZ : Φ Z = (1, 0) := by
    change TauCeti.MvPowerSeries.restrictedLift hφ0 hb _ = _
    rw [TauCeti.MvPowerSeries.restrictedLift_X]; simp [b]
  have hX (f : IsRestricted.subring (R := K) (fun _ : Fin m ↦ 1)) : (Φ (ιX f)).1 = α f :=
    DFunLike.congr_fun
      (TauCeti.MvPowerSeries.isRestricted_subring_ringHom_ext_of_continuous
        (ψ₁ := ((AlgHom.fst K A B).comp (Φ.comp ιX)).toRingHom)
        (continuous_fst.comp ((TauCeti.MvPowerSeries.continuous_restrictedLift hφ0 hb).comp
          (TauCeti.MvPowerSeries.continuous_restrictedRename _)))
        (hA.continuous_algHom α) (fun _ ↦ by simp [AlgHom.commutes]) (fun _ ↦ by simp [Φ, ιX, b])) f
  have hY (g : IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)) : (Φ (ιY g)).2 = β g :=
    DFunLike.congr_fun
      (TauCeti.MvPowerSeries.isRestricted_subring_ringHom_ext_of_continuous
        (ψ₁ := ((AlgHom.snd K A B).comp (Φ.comp ιY)).toRingHom)
        (continuous_snd.comp ((TauCeti.MvPowerSeries.continuous_restrictedLift hφ0 hb).comp
          (TauCeti.MvPowerSeries.continuous_restrictedRename _)))
        (hB.continuous_algHom β) (fun _ ↦ by simp [AlgHom.commutes]) (fun _ ↦ by simp [Φ, ιY, b])) g
  refine ⟨ιX fa * Z + ιY fb * (1 - Z), ?_⟩
  ext <;> simp [map_add, map_mul, map_sub, map_one, hZ, hX, hY]

/-- Any finite indexed product `∀ i, A i` of affinoid `K`-algebras is an affinoid `K`-algebra. -/
theorem pi {ι : Type*} [Finite ι] {A : ι → Type v} [∀ i, CommRing (A i)]
    [∀ i, Algebra K (A i)] (h : ∀ i, IsAffinoidAlgebra K (A i)) :
    IsAffinoidAlgebra K (∀ i, A i) := by
  let _ := Fintype.ofFinite ι
  let eqvFin := AlgEquiv.piCongrLeft K A (Fintype.equivFin ι).symm
  suffices hFin : ∀ (n : ℕ) {B : Fin n → Type v} [∀ j, CommRing (B j)] [∀ j, Algebra K (B j)],
      (∀ j, IsAffinoidAlgebra K (B j)) → IsAffinoidAlgebra K (∀ j, B j) from
    (hFin (Fintype.card ι) fun j ↦ h ((Fintype.equivFin ι).symm j)).of_surjective
      eqvFin.toAlgHom eqvFin.surjective
  intro n; induction n with
  | zero =>
    intro B _ _ _
    exact isAffinoidAlgebra_self.of_surjective (Algebra.ofId K _) fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro B _ _ hB
    exact ((hB 0).prod (ih fun j ↦ hB j.succ)).of_surjective
      (finProdEquiv (K := K) B).toAlgHom (finProdEquiv (K := K) B).surjective

/-- Contraction of maximal ideals along `AlgHom.fst K A B` agrees with `prodEquiv A B ∘ Sum.inl`. -/
@[simp, grind =]
theorem maximalSpectrumComap_fst_eq_prodEquiv_inl {A : Type v} {B : Type w}
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (hA : IsAffinoidAlgebra K A) (x : MaximalSpectrum A) :
    hA.maximalSpectrumComap (AlgHom.fst K A B) x = MaximalSpectrum.prodEquiv A B (Sum.inl x) := by
  ext ⟨a, b⟩; simp [maximalSpectrumComap_asIdeal]

/-- Contraction of maximal ideals along `AlgHom.snd K A B` agrees with `prodEquiv A B ∘ Sum.inr`. -/
@[simp, grind =]
theorem maximalSpectrumComap_snd_eq_prodEquiv_inr {A : Type v} {B : Type w}
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) (y : MaximalSpectrum B) :
    hB.maximalSpectrumComap (AlgHom.snd K A B) y = MaximalSpectrum.prodEquiv A B (Sum.inr y) := by
  ext ⟨a, b⟩; simp [maximalSpectrumComap_asIdeal]

/-- A `K`-algebra equivalence between affinoid algebras preserves the supremum seminorm. -/
theorem supSeminorm_algEquiv {A : Type v} {B : Type w}
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) (e : A ≃ₐ[K] B) (a : A) :
    supSeminorm K (e a) = supSeminorm K a :=
  le_antisymm (hA.supSeminorm_map_le hB e.toAlgHom a)
    (by simpa using hB.supSeminorm_map_le hA e.symm.toAlgHom (e a))

private theorem isAffinoidSubdomainMap_of_idem {D E C : Type v} [CommRing D] [Algebra K D]
    [CommRing E] [Algebra K E] [CommRing C] [Algebra K C]
    (hC : IsAffinoidAlgebra K C) (π : D →ₐ[K] E) (ι : E → D) (u v : D) (huv : u * v = 0)
    (hsum : u + v = 1) (hv_idem : IsIdempotentElem v) (hι_zero : ι 0 = 0) (hι_one : ι 1 = u)
    (hι_add : ∀ x y, ι (x + y) = ι x + ι y) (hι_mul : ∀ x y, ι (x * y) = ι x * ι y)
    (hι_smul : ∀ r : K, ι (algebraMap K E r) = algebraMap K D r * u)
    (hπ_ι : ∀ x, π (ι x) = x) (hdecomp : ∀ d : D, ∃ w : D, d = ι (π d) + w * v)
    (ψ : D →ₐ[K] C)
    (hψ : Set.range (hC.maximalSpectrumComap ψ) ⊆ {z : MaximalSpectrum D | pointNorm K z u = 1}) :
    ∃! χ : E →ₐ[K] C, χ.comp π = ψ := by
  have hψv : ψ v = 0 := by
    have hsup0 : supSeminorm K (ψ v) = 0 := hC.supSeminorm_eq_zero_iff_forall_mem.mpr fun w ↦ by
      have hw1 : pointNorm K w (ψ u) = 1 :=
        (hC.pointNorm_maximalSpectrumComap ψ w u).symm.trans (hψ ⟨w, rfl⟩)
      have hmul : pointNorm K w (ψ u) * pointNorm K w (ψ v) = 0 := by
        rw [← hC.pointNorm_mul, ← map_mul, huv, map_zero, pointNorm_zero]
      rw [hw1, one_mul] at hmul; exact hC.pointNorm_eq_zero_iff.mp hmul
    obtain ⟨n, hn⟩ := hC.supSeminorm_eq_zero_iff.mp hsup0
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : Subsingleton C := subsingleton_of_zero_eq_one (by simpa using hn.symm)
      exact Subsingleton.elim _ _
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      rwa [(hv_idem.map ψ).pow_succ_eq] at hn
  have hψu : ψ u = 1 := by
    have h1 : ψ (u + v) = 1 := by rw [hsum, map_one]
    rwa [map_add, hψv, add_zero] at h1
  let χ : E →ₐ[K] C :=
    { toFun := fun x ↦ ψ (ι x)
      map_one' := by rw [hι_one, hψu]
      map_mul' := fun x y ↦ by rw [hι_mul, map_mul]
      map_zero' := by rw [hι_zero, map_zero]
      map_add' := fun x y ↦ by rw [hι_add, map_add]
      commutes' := fun r ↦ by rw [hι_smul, map_mul, ψ.commutes, hψu, mul_one] }
  refine ⟨χ, AlgHom.ext fun d ↦ ?_, fun χ' hχ' ↦ AlgHom.ext fun x ↦ ?_⟩
  · obtain ⟨w, hd⟩ := hdecomp d
    change ψ (ι (π d)) = ψ d
    conv_rhs => rw [hd]
    rw [map_add, map_mul, hψv, mul_zero, add_zero]
  · simpa [χ, hπ_ι x] using DFunLike.congr_fun hχ' (ι x)

/-- The first coordinate projection `AlgHom.fst K A B : A × B →ₐ[K] A` represents the clopen
affinoid subdomain `{z ∈ Sp(A × B) | |(1, 0)(z)| = 1}`. -/
theorem isAffinoidSubdomainMap_fst {A B : Type v} [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] (hA : IsAffinoidAlgebra K A) :
    IsAffinoidSubdomainMap (AlgHom.fst K A B)
      {z : MaximalSpectrum (A × B) | pointNorm K z (1, 0) = 1} where
  isAffinoidAlgebra := hA
  range_maximalSpectrumComap_subset := by
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_ofPred_eq, hA.pointNorm_maximalSpectrumComap (AlgHom.fst K A B) x (1, 0)]
    exact pointNorm_one
  existsUnique_algHom hC ψ hψ :=
    isAffinoidSubdomainMap_of_idem hC (AlgHom.fst K A B) (fun a ↦ (a, 0)) (1, 0) (0, 1)
      (by ext <;> simp) (by ext <;> simp) (by ext <;> simp) rfl rfl
      (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp) (fun _ ↦ by ext <;> simp)
      (fun _ ↦ rfl) (fun ⟨a, b⟩ ↦ ⟨(0, b), by ext <;> simp⟩) ψ hψ

/-- The second coordinate projection `AlgHom.snd K A B : A × B →ₐ[K] B` represents the
complementary clopen affinoid subdomain `{z ∈ Sp(A × B) | |(0, 1)(z)| = 1}`. -/
theorem isAffinoidSubdomainMap_snd {A B : Type v} [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] (hB : IsAffinoidAlgebra K B) :
    IsAffinoidSubdomainMap (AlgHom.snd K A B)
      {z : MaximalSpectrum (A × B) | pointNorm K z (0, 1) = 1} where
  isAffinoidAlgebra := hB
  range_maximalSpectrumComap_subset := by
    rintro _ ⟨y, rfl⟩
    rw [Set.mem_ofPred_eq, hB.pointNorm_maximalSpectrumComap (AlgHom.snd K A B) y (0, 1)]
    exact pointNorm_one
  existsUnique_algHom hC ψ hψ :=
    isAffinoidSubdomainMap_of_idem hC (AlgHom.snd K A B) (fun b ↦ (0, b)) (0, 1) (1, 0)
      (by ext <;> simp) (by ext <;> simp) (by ext <;> simp) rfl rfl
      (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp) (fun _ ↦ by ext <;> simp)
      (fun _ ↦ rfl) (fun ⟨a, b⟩ ↦ ⟨(a, 0), by ext <;> simp⟩) ψ hψ

/-- The image of `Sp(A) → Sp(A × B)` along `AlgHom.fst K A B` is `{z | |(1, 0)(z)| = 1}`. -/
@[simp, grind =]
theorem range_maximalSpectrumComap_fst {A B : Type v} [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) :
    Set.range (hA.maximalSpectrumComap (AlgHom.fst K A B)) =
      {z : MaximalSpectrum (A × B) | pointNorm K z (1, 0) = 1} :=
  (hA.isAffinoidSubdomainMap_fst (B := B)).range_maximalSpectrumComap (hA.prod hB)

/-- The image of `Sp(B) → Sp(A × B)` along `AlgHom.snd K A B` is `{z | |(0, 1)(z)| = 1}`. -/
@[simp, grind =]
theorem range_maximalSpectrumComap_snd {A B : Type v} [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) :
    Set.range (hB.maximalSpectrumComap (AlgHom.snd K A B)) =
      {z : MaximalSpectrum (A × B) | pointNorm K z (0, 1) = 1} :=
  (hB.isAffinoidSubdomainMap_snd (A := A)).range_maximalSpectrumComap (hA.prod hB)

/-- Non-vacuity witness: the binary product `K × K` is a nontrivial affinoid `K`-algebra whose
Zariski prime spectrum `PrimeSpectrum (K × K)` is disconnected. -/
theorem not_connectedSpace_primeSpectrum_prod_self :
    IsAffinoidAlgebra K (K × K) ∧ Nontrivial (K × K) ∧
      ¬ ConnectedSpace (PrimeSpectrum (K × K)) := by
  refine ⟨(isAffinoidAlgebra_self (K := K)).prod isAffinoidAlgebra_self, inferInstance,
    fun hconn ↦ ?_⟩
  have hidem : IsIdempotentElem ((1, 0) : K × K) := by ext <;> simp
  rcases TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mp hconn
      ((1, 0) : K × K) hidem with h0 | h1
  · exact one_ne_zero (congrArg Prod.fst h0)
  · exact zero_ne_one (congrArg Prod.snd h1)

end Products

end IsAffinoidAlgebra

section SupSeminormProdPi

universe u v w

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- On a binary product `A × B` of affinoid `K`-algebras, `|(a, b)|_sup = max(|a|_sup, |b|_sup)`. -/
@[simp, grind =]
theorem supSeminorm_prod {A : Type v} {B : Type w} [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) (p : A × B) :
    supSeminorm K p = max (supSeminorm K p.1) (supSeminorm K p.2) := by
  have hle (z : MaximalSpectrum (A × B)) :
      pointNorm K z p ≤ max (supSeminorm K p.1) (supSeminorm K p.2) := by
    obtain ⟨x | y, rfl⟩ := (MaximalSpectrum.prodEquiv A B).surjective z
    · exact (pointNorm_prod_inl x p).trans_le
        ((hA.pointNorm_le_supSeminorm x p.1).trans (le_max_left _ _))
    · exact (pointNorm_prod_inr y p).trans_le
        ((hB.pointNorm_le_supSeminorm y p.2).trans (le_max_right _ _))
  have hbdd : BddAbove (Set.range fun z : MaximalSpectrum (A × B) ↦ pointNorm K z p) :=
    ⟨max (supSeminorm K p.1) (supSeminorm K p.2), by rintro _ ⟨z, rfl⟩; exact hle z⟩
  refine le_antisymm (supSeminorm_le (le_max_of_le_left (supSeminorm_nonneg p.1)) hle)
    (max_le ?_ ?_)
  · exact supSeminorm_le (supSeminorm_nonneg p) fun x ↦
      (pointNorm_prod_inl x p).symm.trans_le (pointNorm_le_supSeminorm_of_bddAbove hbdd _)
  · exact supSeminorm_le (supSeminorm_nonneg p) fun y ↦
      (pointNorm_prod_inr y p).symm.trans_le (pointNorm_le_supSeminorm_of_bddAbove hbdd _)

private theorem supSeminorm_pi_fin (n : ℕ) {B : Fin n → Type v} [∀ j, CommRing (B j)]
    [∀ j, Algebra K (B j)] (hB : ∀ j, IsAffinoidAlgebra K (B j)) (f : ∀ j, B j) :
    supSeminorm K f = sSup (insert (0 : ℝ) (Set.range fun j ↦ supSeminorm K (f j))) := by
  induction n with
  | zero =>
    have _ : Subsingleton (∀ j : Fin 0, B j) := inferInstance
    rw [supSeminorm_eq_zero_of_subsingleton, Set.range_eq_empty]; simp
  | succ n ih =>
    let eqvSucc := IsAffinoidAlgebra.finProdEquiv (K := K) B
    have hprod : IsAffinoidAlgebra K (B 0 × ∀ j : Fin n, B j.succ) :=
      (hB 0).prod (IsAffinoidAlgebra.pi fun j ↦ hB j.succ)
    have hf_eq : f = eqvSucc (f 0, fun j ↦ f j.succ) := by
      ext j; refine Fin.cases ?_ (fun _ ↦ ?_) j <;> rfl
    rw [congrArg (supSeminorm K) hf_eq,
      hprod.supSeminorm_algEquiv (IsAffinoidAlgebra.pi hB) eqvSucc,
      supSeminorm_prod (hB 0) (IsAffinoidAlgebra.pi fun j ↦ hB j.succ), ih (fun j ↦ hB j.succ)]
    dsimp only
    have hset : insert (0 : ℝ) (Set.range fun j : Fin (n + 1) ↦ supSeminorm K (f j)) =
        insert (supSeminorm K (f 0))
          (insert (0 : ℝ) (Set.range fun j : Fin n ↦ supSeminorm K (f j.succ))) := by
      ext r; simp only [Set.mem_insert_iff, Set.mem_range, Fin.exists_fin_succ]; tauto
    rw [hset, csSup_insert (Set.Finite.bddAbove (Set.Finite.insert 0 (Set.finite_range _)))
      (Set.insert_nonempty _ _)]

/-- On any finite indexed product `∀ i, A i` of affinoid `K`-algebras (including `ι` empty), the
supremum seminorm of `f` equals `sSup (insert 0 (Set.range fun i ↦ supSeminorm K (f i)))`. -/
theorem supSeminorm_pi {ι : Type*} [Finite ι] {A : ι → Type v} [∀ i, CommRing (A i)]
    [∀ i, Algebra K (A i)] (h : ∀ i, IsAffinoidAlgebra K (A i)) (f : ∀ i, A i) :
    supSeminorm K f = sSup (insert (0 : ℝ) (Set.range fun i ↦ supSeminorm K (f i))) := by
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let eqvFin : (∀ i : ι, A i) ≃ₐ[K] ∀ j : Fin (Fintype.card ι), A (e.symm j) :=
    AlgEquiv.piCongrLeft' K A e
  have hcast {i₁ i₂ : ι} (hi : i₁ = i₂) :
      supSeminorm K (f i₁) = supSeminorm K (f i₂) := by subst hi; rfl
  rw [← (IsAffinoidAlgebra.pi h).supSeminorm_algEquiv
      (IsAffinoidAlgebra.pi fun j ↦ h (e.symm j)) eqvFin,
    supSeminorm_pi_fin (Fintype.card ι) (fun j ↦ h (e.symm j))]
  have hrange : (Set.range fun j : Fin (Fintype.card ι) ↦ supSeminorm K (eqvFin f j)) =
      Set.range fun i : ι ↦ supSeminorm K (f i) := by
    ext r; constructor
    · rintro ⟨j, rfl⟩; exact ⟨e.symm j, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨e i, hcast (e.symm_apply_apply i)⟩
  rw [hrange]

/-- On a nonempty finite indexed product `∀ i, A i` of affinoid `K`-algebras, the supremum seminorm
of `f` equals `⨆ i, supSeminorm K (f i)`. -/
theorem supSeminorm_pi_of_nonempty {ι : Type*} [Finite ι] [Nonempty ι] {A : ι → Type v}
    [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)] (h : ∀ i, IsAffinoidAlgebra K (A i))
    (f : ∀ i, A i) :
    supSeminorm K f = ⨆ i, supSeminorm K (f i) := by
  let _ := Fintype.ofFinite ι
  rw [supSeminorm_pi h f, iSup]
  refine le_antisymm (csSup_le (Set.insert_nonempty _ _) ?_)
    (csSup_le (Set.range_nonempty _) fun r hr ↦
      le_csSup (Set.Finite.bddAbove (Set.Finite.insert 0 (Set.finite_range _)))
        (Set.mem_insert_of_mem 0 hr))
  rintro r (rfl | ⟨i, rfl⟩)
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (supSeminorm_nonneg (f i₀)).trans (le_csSup (Set.finite_range _).bddAbove ⟨i₀, rfl⟩)
  · exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

end SupSeminormProdPi

namespace IsAffinoidAlgebra

section ConnectedComponentsQuotient

universe u v

/-- Each connected-component quotient `A ⧸ Ideal.span {1 - e_c}` of an affinoid `K`-algebra `A` is
an affinoid `K`-algebra. -/
theorem isAffinoidAlgebra_connectedComponentsQuotient {K : Type u} [NormedField K]
    [IsUltrametricDist K] {A : Type v} [CommRing A] [Algebra K A] (hA : IsAffinoidAlgebra K A)
    [DiscreteTopology (ConnectedComponents (PrimeSpectrum A))]
    (c : ConnectedComponents (PrimeSpectrum A)) :
    IsAffinoidAlgebra K
      (A ⧸ Ideal.span {1 - PrimeSpectrum.connectedComponentsIdempotent c}) :=
  hA.quotient _

end ConnectedComponentsQuotient

section ConnectedComponents

universe u v

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The Zariski prime spectrum `PrimeSpectrum A` of an affinoid `K`-algebra has finitely many
connected components. -/
theorem finite_connectedComponents_primeSpectrum {A : Type v} [CommRing A] [Algebra K A]
    (hA : IsAffinoidAlgebra K A) :
    Finite (ConnectedComponents (PrimeSpectrum A)) := by
  have _ : IsNoetherianRing A := hA.isNoetherianRing
  exact TauCeti.finite_connectedComponents_of_noetherianSpace

/-- The connected-component quotient `ConnectedComponents (PrimeSpectrum A)` of an affinoid
`K`-algebra carries the discrete topology. -/
theorem discreteTopology_connectedComponents_primeSpectrum {A : Type v} [CommRing A] [Algebra K A]
    (hA : IsAffinoidAlgebra K A) :
    DiscreteTopology (ConnectedComponents (PrimeSpectrum A)) := by
  have _ : Finite (ConnectedComponents (PrimeSpectrum A)) :=
    hA.finite_connectedComponents_primeSpectrum
  infer_instance

/-- Identification of `PrimeSpectrum.connectedComponentsIdeal c` with
`Ideal.span {1 - PrimeSpectrum.connectedComponentsIdempotent c}` on an affinoid `K`-algebra. -/
theorem connectedComponentsIdeal_eq_span {A : Type v} [CommRing A] [Algebra K A]
    (hA : IsAffinoidAlgebra K A) [hd : DiscreteTopology (ConnectedComponents (PrimeSpectrum A))]
    (c : ConnectedComponents (PrimeSpectrum A)) :
    PrimeSpectrum.connectedComponentsIdeal c =
      Ideal.span {1 - PrimeSpectrum.connectedComponentsIdempotent c} := by
  have _ : IsNoetherianRing A := hA.isNoetherianRing
  have hd' : DiscreteTopology (ConnectedComponents (PrimeSpectrum A)) := inferInstance
  have hdisc : hd = hd' := Subsingleton.elim _ _
  subst hdisc; obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c; ext r
  rw [PrimeSpectrum.connectedComponentsIdeal_mk, PrimeSpectrum.mem_connectedComponentIdeal_iff,
    PrimeSpectrum.connectedComponentsIdempotent_mk, Ideal.mem_span_singleton']

/-- Each connected-component quotient `A ⧸ Ideal.span {1 - e_c}` of an affinoid `K`-algebra `A` has
nonempty connected Zariski prime spectrum. -/
theorem connectedSpace_primeSpectrum_connectedComponentsQuotient {A : Type v} [CommRing A]
    [Algebra K A] (hA : IsAffinoidAlgebra K A)
    [DiscreteTopology (ConnectedComponents (PrimeSpectrum A))]
    (c : ConnectedComponents (PrimeSpectrum A)) :
    ConnectedSpace
      (PrimeSpectrum (A ⧸ Ideal.span {1 - PrimeSpectrum.connectedComponentsIdempotent c})) := by
  rw [← hA.connectedComponentsIdeal_eq_span c]
  exact PrimeSpectrum.connectedSpace_quotient_connectedComponentsIdeal c

end ConnectedComponents

section ConnectedComponentsIdempotents

universe v

/-- For any commutative ring `A` whose prime spectrum has finitely many connected components, the
component-selecting idempotents `(e_c)_{c ∈ π₀(Spec A)}` are nonzero and form a complete family of
pairwise orthogonal idempotents in `A`. -/
theorem completeOrthogonalIdempotents_connectedComponentsIdempotent {A : Type v} [CommRing A]
    [Fintype (ConnectedComponents (PrimeSpectrum A))] :
    (∀ c : ConnectedComponents (PrimeSpectrum A),
        PrimeSpectrum.connectedComponentsIdempotent c ≠ (0 : A)) ∧
      CompleteOrthogonalIdempotents
        (PrimeSpectrum.connectedComponentsIdempotent : ConnectedComponents (PrimeSpectrum A) → A) :=
  ⟨PrimeSpectrum.connectedComponentsIdempotent_ne_zero,
    PrimeSpectrum.completeOrthogonalIdempotents_connectedComponentsIdempotent⟩

end ConnectedComponentsIdempotents

section ConnectedComponents

universe u v

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Canonical `K`-algebra isomorphism decomposing an affinoid `K`-algebra `A` into the finite
product of its connected-component quotients `A ⧸ Ideal.span {1 - e_c}` over
`c : ConnectedComponents (PrimeSpectrum A)`. -/
noncomputable def connectedComponentsAlgEquiv {A : Type v} [CommRing A] [Algebra K A]
    (hA : IsAffinoidAlgebra K A)
    [DiscreteTopology (ConnectedComponents (PrimeSpectrum A))] :
    A ≃ₐ[K] ∀ c : ConnectedComponents (PrimeSpectrum A),
      A ⧸ Ideal.span {1 - PrimeSpectrum.connectedComponentsIdempotent c} := by
  have _ : Finite (ConnectedComponents (PrimeSpectrum A)) :=
    hA.finite_connectedComponents_primeSpectrum
  let eqv := PrimeSpectrum.ringEquivPiQuotientConnectedComponentsIdeal (R := A)
  let e1 : A ≃ₐ[K] ∀ c : ConnectedComponents (PrimeSpectrum A),
      A ⧸ PrimeSpectrum.connectedComponentsIdeal c :=
    AlgEquiv.ofRingEquiv (f := eqv) fun r ↦ by
      ext c
      change eqv (algebraMap K A r) c =
        Ideal.Quotient.mk (PrimeSpectrum.connectedComponentsIdeal c) (algebraMap K A r)
      exact PrimeSpectrum.ringEquivPiQuotientConnectedComponentsIdeal_apply _ _
  exact e1.trans (AlgEquiv.piCongrRight fun c ↦
    Ideal.quotientEquivAlgOfEq K (hA.connectedComponentsIdeal_eq_span c))

/-- Coordinate evaluation of `IsAffinoidAlgebra.connectedComponentsAlgEquiv` at component `c`. -/
@[simp, grind =]
theorem connectedComponentsAlgEquiv_apply {A : Type v} [CommRing A] [Algebra K A]
    (hA : IsAffinoidAlgebra K A)
    [DiscreteTopology (ConnectedComponents (PrimeSpectrum A))]
    (a : A) (c : ConnectedComponents (PrimeSpectrum A)) :
    hA.connectedComponentsAlgEquiv a c =
      Ideal.Quotient.mk (Ideal.span {1 - PrimeSpectrum.connectedComponentsIdempotent c}) a := by
  have _ : Finite (ConnectedComponents (PrimeSpectrum A)) :=
    hA.finite_connectedComponents_primeSpectrum
  simp [connectedComponentsAlgEquiv]

end ConnectedComponents

section NormedConnectedComponents

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]

/-- When `A` is a completely normed affinoid `K`-algebra, the connected-component decomposition
`hA.connectedComponentsAlgEquiv` upgrades to a topological `K`-algebra homeomorphism
`A ≃A[K] ∀ c, A ⧸ Ideal.span {1 - e_c}` for the quotient norms on the component quotients. -/
noncomputable def connectedComponentsContinuousAlgEquiv (hA : IsAffinoidAlgebra K A)
    [DiscreteTopology (ConnectedComponents (PrimeSpectrum A))] :
    A ≃A[K] ∀ c : ConnectedComponents (PrimeSpectrum A),
      A ⧸ Ideal.span {1 - PrimeSpectrum.connectedComponentsIdempotent c} :=
  have _ : Finite (ConnectedComponents (PrimeSpectrum A)) :=
    hA.finite_connectedComponents_primeSpectrum
  let _ : Fintype (ConnectedComponents (PrimeSpectrum A)) :=
    Fintype.ofFinite (ConnectedComponents (PrimeSpectrum A))
  have _ (c : ConnectedComponents (PrimeSpectrum A)) :
      IsClosed ((Ideal.span {1 - PrimeSpectrum.connectedComponentsIdempotent c} : Ideal A) :
        Set A) :=
    hA.isClosed_ideal _
  (IsAffinoidAlgebra.pi fun _ ↦ hA.quotient _).toContinuousAlgEquiv hA.connectedComponentsAlgEquiv

/-- Coordinate evaluation of `IsAffinoidAlgebra.connectedComponentsContinuousAlgEquiv` at
component `c`. -/
@[simp, grind =]
theorem connectedComponentsContinuousAlgEquiv_apply (hA : IsAffinoidAlgebra K A)
    [DiscreteTopology (ConnectedComponents (PrimeSpectrum A))]
    (a : A) (c : ConnectedComponents (PrimeSpectrum A)) :
    hA.connectedComponentsContinuousAlgEquiv a c =
      Ideal.Quotient.mk (Ideal.span {1 - PrimeSpectrum.connectedComponentsIdempotent c}) a := by
  have _ : Finite (ConnectedComponents (PrimeSpectrum A)) :=
    hA.finite_connectedComponents_primeSpectrum
  let _ : Fintype (ConnectedComponents (PrimeSpectrum A)) :=
    Fintype.ofFinite (ConnectedComponents (PrimeSpectrum A))
  have _ (c : ConnectedComponents (PrimeSpectrum A)) :
      IsClosed ((Ideal.span {1 - PrimeSpectrum.connectedComponentsIdempotent c} : Ideal A) :
        Set A) :=
    hA.isClosed_ideal _
  change (IsAffinoidAlgebra.pi fun _ ↦ hA.quotient _).toContinuousAlgEquiv
      hA.connectedComponentsAlgEquiv a c = _
  rw [coe_toContinuousAlgEquiv, hA.connectedComponentsAlgEquiv_apply]

end NormedConnectedComponents

section ConnectedCanonicalReduction

variable {K : Type*} [NontriviallyNormedField K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]

include K in
/-- For any complete ultrametric normed `K`-algebra `A` over a nontrivially normed field `K` (in
particular any completely normed affinoid `K`-algebra), `PrimeSpectrum A` is connected if and only
if `PrimeSpectrum (Huber.CanonicalReduction A)` is connected. -/
theorem connectedSpace_primeSpectrum_iff_canonicalReduction :
    ConnectedSpace (PrimeSpectrum A) ↔
      ConnectedSpace (PrimeSpectrum (Huber.CanonicalReduction A)) := by
  have _ : Huber.IsTateRing A := Huber.IsTateRing.of_normedAlgebra K A
  have _ : Huber.IsHuberRing A := inferInstance
  rcases subsingleton_or_nontrivial A with _ | _
  · have _ : Subsingleton (Huber.powerBoundedSubring A) := inferInstance
    have _ : Subsingleton (Huber.CanonicalReduction A) := inferInstance
    have hempty1 : IsEmpty (PrimeSpectrum A) := ⟨fun p ↦ p.isPrime.ne_top (Subsingleton.elim _ _)⟩
    have hempty2 : IsEmpty (PrimeSpectrum (Huber.CanonicalReduction A)) :=
      ⟨fun p ↦ p.isPrime.ne_top (Subsingleton.elim _ _)⟩
    exact ⟨fun h ↦ False.elim (hempty1.false (Classical.choice h.toNonempty)),
      fun h ↦ False.elim (hempty2.false (Classical.choice h.toNonempty))⟩
  · have _ : Nontrivial (Huber.CanonicalReduction A) := by
      refine ⟨0, 1, fun h01 ↦ ?_⟩
      have hmk : Huber.CanonicalReduction.mk A 1 = 0 := (map_one _).trans h01.symm
      have hnil : IsTopologicallyNilpotent (1 : A) := by
        simpa using Huber.CanonicalReduction.mk_eq_zero_iff.mp hmk
      have htend : Tendsto (fun n : ℕ ↦ (1 : A) ^ n) atTop (𝓝 0) := hnil
      simp only [one_pow] at htend
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)
    rw [TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one,
      TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one]
    let eqv := Huber.CanonicalReduction.idempotentEquiv A
    have h0 : (eqv ⟨0, IsIdempotentElem.zero⟩).1 = 0 :=
      (Huber.CanonicalReduction.coe_idempotentEquiv_apply _).trans (map_zero _)
    have h1 : (eqv ⟨1, IsIdempotentElem.one⟩).1 = 1 :=
      (Huber.CanonicalReduction.coe_idempotentEquiv_apply _).trans (map_one _)
    constructor
    · intro h ē hē
      obtain ⟨⟨e, he⟩, heq⟩ := eqv.surjective ⟨ē, hē⟩
      rcases h e he with rfl | rfl
      · exact .inl ((congrArg Subtype.val heq).symm.trans h0)
      · exact .inr ((congrArg Subtype.val heq).symm.trans h1)
    · intro h e he
      rcases h (eqv ⟨e, he⟩).1 (eqv ⟨e, he⟩).2 with hzero | hone
      · exact .inl (congrArg Subtype.val (eqv.injective (Subtype.ext (hzero.trans h0.symm))))
      · exact .inr (congrArg Subtype.val (eqv.injective (Subtype.ext (hone.trans h1.symm))))

end ConnectedCanonicalReduction

end IsAffinoidAlgebra

end TauCeti

end
