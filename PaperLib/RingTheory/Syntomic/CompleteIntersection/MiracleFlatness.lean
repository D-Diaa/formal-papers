module

public import PaperLib.RingTheory.Syntomic.CompleteIntersection.Basic
public import TauCeti.RingTheory.Syntomic.StandardSyntomic

import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.CohenMacaulay.Presentation
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Local Regularity and Unconditional Miracle Flatness

This module establishes local regular-sequence criteria and unconditional miracle flatness for
complete-intersection presentations:

1. **Field-base local regularity** (`Algebra.Presentation.isRegular_localization_atPrime`): over a
   field `k`, a finite presentation with `n + c` generators and `c` relations of a `k`-algebra `B`
   with `ringKrullDim B ≤ n` has relations forming a regular sequence at every prime localization
   of the polynomial ring.
2. **Noetherian-base local regularity and flatness**
   (`Algebra.Presentation.isRegular_and_flat_localization_of_isNoetherianRing`): over a Noetherian
   base ring `R`, the fibre-dimension bound at the single prime `p = q ∩ R` suffices to lift
   regularity of the relations and deduce `R`-flatness of `Localization.AtPrime q`.
3. **Unconditional miracle flatness and complete-intersection equivalence**
   (`Algebra.Presentation.flat_of_ringKrullDim_fiber_le`,
   `Algebra.Presentation.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le`,
   `Algebra.isRelativeCompleteIntersection_iff_isStandardSyntomicOfRelativeDimension`): descending
   the finite presentation to the finitely generated `ℤ`-subalgebra spanned by its coefficients
   proves automatic `R`-flatness over an arbitrary commutative base ring `R`, identifying
   `Algebra.IsRelativeCompleteIntersection n R S` with
   `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R S`.

## Main declarations

- `Algebra.Presentation.isRegular_localization_atPrime`
- `Algebra.Presentation.isRegular_and_flat_localization_of_isNoetherianRing`
- `Algebra.Presentation.flat_of_ringKrullDim_fiber_le`
- `Algebra.Presentation.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le`
- `Algebra.isRelativeCompleteIntersection_iff_isStandardSyntomicOfRelativeDimension`
-/

public section

open TensorProduct IsLocalRing RingTheory.Sequence
open scoped Pointwise

namespace Algebra.Presentation

private lemma ofList_ofFn_eq_span_range {R : Type*} [CommSemiring R] {c : ℕ} (f : Fin c → R) :
    Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) := by
  apply congrArg Ideal.span; ext x; simp [List.mem_ofFn]

private lemma isWeaklyRegular_quotient_of_ringEquiv {L B : Type*} [CommRing L] [CommRing B]
    (I : Ideal B) (e : L ≃+* B ⧸ I) {c : ℕ} (fL : Fin c → L) (fB : Fin c → B)
    (he : ∀ i, e (fL i) = Ideal.Quotient.mk I (fB i)) (hreg : IsWeaklyRegular L (List.ofFn fL)) :
    IsWeaklyRegular (B ⧸ I) (List.ofFn fB) := by
  rw [← isWeaklyRegular_map_algebraMap_iff (B ⧸ I) (B ⧸ I) (List.ofFn fB)]
  refine (e.toAddEquiv.isWeaklyRegular_congr ?_).mp hreg
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
  refine List.forall₂_map_right_iff.mpr (List.forall₂_map_left_iff.mpr ?_)
  refine List.forall₂_same.mpr fun i _ x ↦ ?_
  change e (fL i * x) = Ideal.Quotient.mk I (fB i) * e x
  rw [map_mul, he i]

private lemma cast_isRegular_atPrime {A : Type*} [CommRing A] {I₁ I₂ : Ideal A}
    [I₁.IsPrime] [I₂.IsPrime] (rs : List A) (h : I₁ = I₂)
    (hreg : IsRegular (Localization.AtPrime I₁)
      (rs.map (algebraMap A (Localization.AtPrime I₁)))) :
    IsRegular (Localization.AtPrime I₂)
      (rs.map (algebraMap A (Localization.AtPrime I₂))) := by
  subst h; convert hreg

/-- Over a field `k`, if `P : Algebra.Presentation k B ι (Fin c)` presents a `k`-algebra `B` of
Krull dimension at most `n` with `Nat.card ι = n + c`, then at every prime `q` of `B` the images of
the relations `List.ofFn P.relation` form a regular sequence in `Localization.AtPrime q̃`, where
`q̃ = q.comap (algebraMap P.Ring B)`. -/
theorem isRegular_localization_atPrime {k B ι : Type*} [Field k] [CommRing B] [Algebra k B]
    [Finite ι] {n c : ℕ} (P : Presentation k B ι (Fin c)) (hcard : Nat.card ι = n + c)
    (hdim : ringKrullDim B ≤ n) (q : Ideal B) [q.IsPrime] :
    IsRegular (Localization.AtPrime (q.comap (algebraMap P.Ring B)))
      ((List.ofFn P.relation).map
        (algebraMap P.Ring (Localization.AtPrime (q.comap (algebraMap P.Ring B))))) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have := P.finitePresentation_of_isFinite
  obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q (Ideal.IsPrime.ne_top inferInstance)
  have : m.IsMaximal := hm
  let m' := m.comap (algebraMap P.Ring B)
  let q' := q.comap (algebraMap P.Ring B)
  have : m'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ P.algebraMap_surjective
  have hqm' : q' ≤ m' := Ideal.comap_mono hqm
  let Q := Localization.AtPrime m'
  let Bm := Localization.AtPrime m
  have hT : m'.primeCompl.map (algebraMap P.Ring B) = m.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective _ P.algebraMap_surjective m
  have : IsLocalization (m'.primeCompl.map (algebraMap P.Ring B)) Bm := by rw [hT]; infer_instance
  let φ : Q →+* Bm := IsLocalization.map Bm (algebraMap P.Ring B)
    (hT.symm ▸ m'.primeCompl.le_comap_map)
  let : Algebra Q Bm := φ.toAlgebra
  have hsurj : Function.Surjective (algebraMap Q Bm) :=
    IsLocalization.map_surjective_of_surjective _ _ _ P.algebraMap_surjective
  let rsQ : List Q := (List.ofFn P.relation).map (algebraMap P.Ring Q)
  have hker_rel : RingHom.ker (algebraMap P.Ring B) = Ideal.ofList (List.ofFn P.relation) :=
    (ofList_ofFn_eq_span_range P.relation).trans P.span_range_relation_eq_ker |>.symm
  have hkerQ : RingHom.ker (algebraMap Q Bm) = Ideal.ofList rsQ := by
    change RingHom.ker φ = Ideal.ofList rsQ
    rw [IsLocalization.ker_map (S := Q) Bm (algebraMap P.Ring B) hT, hker_rel, Ideal.map_ofList]
  have hrs_max : ∀ r ∈ rsQ, r ∈ maximalIdeal Q := fun r hr ↦ by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    have hgk : algebraMap P.Ring B g = 0 := RingHom.mem_ker.mp (hker_rel ▸ Ideal.subset_span hg)
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff Q m']; simp [m', hgk]
  have hQ_dim : ringKrullDim Q = Nat.card ι := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m' Q,
      MvPolynomial.height_eq_natCard_of_isMaximal]; rfl
  let e_quot : (Q ⧸ RingHom.ker (algebraMap Q Bm)) ≃ₐ[Q] Bm :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId Q Bm) hsurj
  have hsmul : Ideal.ofList rsQ • (⊤ : Submodule Q Q) = RingHom.ker (algebraMap Q Bm) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, hkerQ]
  have hsupp_quot : Module.supportDim Q (Q ⧸ (Ideal.ofList rsQ • ⊤ : Submodule Q Q)) ≤ n := by
    rw [Module.supportDim_eq_of_equiv (Submodule.quotEquivOfEq _ _ hsmul),
      Module.supportDim_quotient_eq_ringKrullDim,
      ringKrullDim_eq_of_ringEquiv e_quot.toRingEquiv,
      IsLocalization.AtPrime.ringKrullDim_eq_height m Bm]
    exact Ideal.height_le_ringKrullDim_of_isPrime.trans hdim
  have hCM : Module.IsCohenMacaulay Q Q := TauCeti.IsRegularLocalRing.isCohenMacaulay
  have hregQ : IsRegular Q rsQ := by
    refine (hCM.isRegular_iff_supportDim_add_length_eq_supportDim rsQ hrs_max).mpr ?_
    refine le_antisymm ?_ (Module.supportDim_le_supportDim_quotient_add_length rsQ hrs_max)
    have hlen : rsQ.length = c := by simp [rsQ]
    rw [Module.supportDim_self_eq_ringKrullDim, hQ_dim, hlen, hcard, Nat.cast_add]; gcongr
  let Pq : Ideal Q := q'.map (algebraMap P.Ring Q)
  have : Pq.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime m' hqm'
  have hPq_under : Pq.comap (algebraMap P.Ring Q) = q' :=
    Ideal.under_map_of_isLocalizationAtPrime m' hqm'
  have hrs_Pq : ∀ r ∈ rsQ, r ∈ Pq := fun r hr ↦ by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    have hgk : algebraMap P.Ring B g = 0 := RingHom.mem_ker.mp (hker_rel ▸ Ideal.subset_span hg)
    exact Ideal.mem_map_of_mem _ (by simp [q', hgk])
  have hregPq :=
    hregQ.toIsWeaklyRegular.isRegular_of_isLocalization_of_mem (Localization.AtPrime Pq) Pq hrs_Pq
  have : IsLocalization.AtPrime (Localization.AtPrime Pq) q' := by
    have hloc : IsLocalization.AtPrime (Localization.AtPrime Pq) (Pq.comap (algebraMap P.Ring Q)) :=
      inferInstance
    simpa only [hPq_under] using hloc
  let e_loc : Localization.AtPrime Pq ≃ₐ[P.Ring] Localization.AtPrime q' :=
    IsLocalization.algEquiv q'.primeCompl (Localization.AtPrime Pq) (Localization.AtPrime q')
  refine (e_loc.toAddEquiv.isRegular_congr ?_).mp hregPq
  rw [List.map_map]
  refine List.forall₂_map_right_iff.mpr (List.forall₂_map_left_iff.mpr ?_)
  refine List.forall₂_same.mpr fun g _ x ↦ ?_
  change e_loc (algebraMap Q (Localization.AtPrime Pq) (algebraMap P.Ring Q g) * x) =
    algebraMap P.Ring (Localization.AtPrime q') g * e_loc x
  rw [map_mul, ← IsScalarTower.algebraMap_apply P.Ring Q (Localization.AtPrime Pq),
    AlgEquiv.commutes]

private lemma isWeaklyRegular_quotient_map_atPrime {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (p : Ideal R) [p.IsPrime] (Q' : Ideal (p.Fiber B)) [Q'.IsPrime] {c : ℕ}
    (f : Fin c → B)
    (hweak : IsWeaklyRegular (Localization.AtPrime Q')
      (List.ofFn fun i ↦
        algebraMap (p.Fiber B) (Localization.AtPrime Q') ((1 : p.ResidueField) ⊗ₜ[R] f i))) :
    IsWeaklyRegular
      (Localization.AtPrime (Q'.comap Algebra.TensorProduct.includeRight) ⧸
        p.map (algebraMap R (Localization.AtPrime (Q'.comap Algebra.TensorProduct.includeRight))))
      (List.ofFn fun i ↦ algebraMap B
        (Localization.AtPrime (Q'.comap Algebra.TensorProduct.includeRight)) (f i)) := by
  let Ar :=
    Localization.AtPrime (Q'.comap (Algebra.TensorProduct.includeRight : B →ₐ[R] p.Fiber B))
  have hmap : (p.map (algebraMap R B)).map (algebraMap B Ar) = p.map (algebraMap R Ar) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have haux (i : Fin c) :
      (Ideal.Fiber.algEquivAux₂ p Q').toRingEquiv
          (algebraMap (p.Fiber B) (Localization.AtPrime Q') ((1 : p.ResidueField) ⊗ₜ[R] f i)) =
        Ideal.Quotient.mk _ (algebraMap B Ar (f i)) := by
    rw [AlgEquiv.coe_toRingEquiv, Ideal.Fiber.algEquivAux₂_algebraMap_one_tmul,
      IsScalarTower.algebraMap_apply B Ar _, Ideal.Quotient.algebraMap_eq]
  have hweak1 : IsWeaklyRegular (Ar ⧸ (p.map (algebraMap R B)).map (algebraMap B Ar))
      (List.ofFn fun i ↦ algebraMap B Ar (f i)) :=
    isWeaklyRegular_quotient_of_ringEquiv _ (Ideal.Fiber.algEquivAux₂ p Q').toRingEquiv _ _ haux
      hweak
  exact ((Submodule.quotEquivOfEq _ _ hmap).isWeaklyRegular_congr _).mp hweak1

private lemma exists_fiber_prime_isWeaklyRegular {R S ι : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Finite ι] {n c : ℕ} (P : Presentation R S ι (Fin c))
    (hcard : Nat.card ι = n + c) (q : Ideal S) [q.IsPrime]
    (hfib : ringKrullDim ((q.comap (algebraMap R S)).Fiber S) ≤ n) :
    let p : Ideal R := q.comap (algebraMap R S)
    have : p.IsPrime := Ideal.IsPrime.comap _
    ∃ (Q' : Ideal (p.Fiber P.Ring)) (_ : Q'.IsPrime),
      Q'.comap (Algebra.TensorProduct.includeRight : P.Ring →ₐ[R] p.Fiber P.Ring) =
        q.comap (algebraMap P.Ring S) ∧
      IsWeaklyRegular (Localization.AtPrime Q')
        (List.ofFn fun i ↦
          algebraMap (p.Fiber P.Ring) (Localization.AtPrime Q')
            ((1 : p.ResidueField) ⊗ₜ[R] P.relation i)) := by
  intro p _
  obtain ⟨Q, hQ_prime, hQ_comap⟩ :
      ∃ Q : Ideal (p.Fiber S), Q.IsPrime ∧
        Q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) = q := by
    let e := PrimeSpectrum.preimageEquivFiber R S ⟨p, inferInstance⟩
    refine ⟨(e ⟨⟨q, inferInstance⟩, rfl⟩).asIdeal, inferInstance, ?_⟩
    have h1 := congrArg Subtype.val (e.symm_apply_apply ⟨⟨q, inferInstance⟩, rfl⟩)
    rwa [PrimeSpectrum.preimageEquivFiber_symm_apply_coe, PrimeSpectrum.ext_iff,
      PrimeSpectrum.comap_asIdeal] at h1
  have : Q.IsPrime := hQ_prime
  let Pp : Presentation p.ResidueField (p.Fiber S) ι (Fin c) := P.baseChange p.ResidueField
  let Q_tilde : Ideal Pp.Ring := Q.comap (algebraMap Pp.Ring (p.Fiber S))
  have hreg_fib := Pp.isRegular_localization_atPrime hcard hfib Q
  let e_mv : p.Fiber P.Ring ≃ₐ[p.ResidueField] Pp.Ring :=
    MvPolynomial.algebraTensorAlgEquiv R p.ResidueField
  let Q' : Ideal (p.Fiber P.Ring) :=
    Q_tilde.comap (e_mv.toRingEquiv : p.Fiber P.Ring →+* Pp.Ring)
  have : Q'.IsPrime := Ideal.IsPrime.comap _
  refine ⟨Q', inferInstance, ?_, ?_⟩
  · ext g
    have hmap : algebraMap Pp.Ring (p.Fiber S) (e_mv ((1 : p.ResidueField) ⊗ₜ[R] g)) =
        (1 : p.ResidueField) ⊗ₜ[R] algebraMap P.Ring S g := by
      have hg_mv : e_mv ((1 : p.ResidueField) ⊗ₜ[R] g) =
          MvPolynomial.map (algebraMap R p.ResidueField) g := by simp [e_mv]
      rw [hg_mv, Generators.algebraMap_apply, Generators.algebraMap_apply,
        MvPolynomial.aeval_map_algebraMap]
      have hcomm : (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField)).comp
          (MvPolynomial.aeval P.val) = MvPolynomial.aeval Pp.val := by
        ext i; simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          Algebra.TensorProduct.includeRight_apply]; rfl
      exact (DFunLike.congr_fun hcomm g).symm
    change algebraMap Pp.Ring (p.Fiber S) (e_mv ((1 : p.ResidueField) ⊗ₜ[R] g)) ∈ Q ↔
      algebraMap P.Ring S g ∈ q
    rw [hmap, ← hQ_comap, Ideal.mem_comap, Algebra.TensorProduct.includeRight_apply]
  · let e_loc_mv : Localization.AtPrime Q' ≃+* Localization.AtPrime Q_tilde :=
      Localization.localRingEquiv Q' Q_tilde e_mv.toRingEquiv rfl
    have hreg_fn : IsWeaklyRegular (Localization.AtPrime Q_tilde)
        (List.ofFn fun i ↦ algebraMap Pp.Ring (Localization.AtPrime Q_tilde) (Pp.relation i)) := by
      have hlist : (List.ofFn Pp.relation).map (algebraMap Pp.Ring (Localization.AtPrime Q_tilde)) =
          List.ofFn fun i ↦ algebraMap Pp.Ring (Localization.AtPrime Q_tilde) (Pp.relation i) := by
        rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]; rfl
      exact hlist ▸ hreg_fib.toIsWeaklyRegular
    refine (e_loc_mv.symm.toAddEquiv.isWeaklyRegular_congr ?_).mp hreg_fn
    rw [List.ofFn_eq_map, List.ofFn_eq_map]
    refine List.forall₂_map_right_iff.mpr (List.forall₂_map_left_iff.mpr ?_)
    refine List.forall₂_same.mpr fun i _ x ↦ ?_
    have hi : e_loc_mv.symm (algebraMap Pp.Ring (Localization.AtPrime Q_tilde) (Pp.relation i)) =
        algebraMap (p.Fiber P.Ring) (Localization.AtPrime Q')
          ((1 : p.ResidueField) ⊗ₜ[R] P.relation i) := by
      rw [RingEquiv.symm_apply_eq]; symm
      exact (Localization.localRingHom_to_map Q' Q_tilde e_mv.toRingEquiv rfl
        ((1 : p.ResidueField) ⊗ₜ[R] P.relation i)).trans (by simp [Pp, e_mv])
    change e_loc_mv.symm (algebraMap Pp.Ring _ (Pp.relation i) * x) = _ * e_loc_mv.symm x
    rw [map_mul, hi]

private lemma flat_localization_of_flat_quotient_atPrime {R S ι : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {c : ℕ} (P : Presentation R S ι (Fin c)) (q : Ideal S) [q.IsPrime]
    (r' : Ideal P.Ring) [r'.IsPrime] (hr'_eq : r' = q.comap (algebraMap P.Ring S))
    (hflat_quot : Module.Flat R
      (Localization.AtPrime r' ⧸
        (Ideal.ofList ((List.ofFn P.relation).map (algebraMap P.Ring (Localization.AtPrime r'))) •
          ⊤ : Submodule (Localization.AtPrime r') (Localization.AtPrime r')))) :
    Module.Flat R (Localization.AtPrime q) := by
  let Ar := Localization.AtPrime r'
  let Sq := Localization.AtPrime q
  have hker_rel : RingHom.ker (algebraMap P.Ring S) = Ideal.ofList (List.ofFn P.relation) :=
    (ofList_ofFn_eq_span_range P.relation).trans P.span_range_relation_eq_ker |>.symm
  have hr'_compl : r'.primeCompl.map (algebraMap P.Ring S) = q.primeCompl := by
    ext x
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [SetLike.ext_iff.mp hr'_eq y, Ideal.mem_comap] at hy
    · intro hx
      obtain ⟨y, rfl⟩ := P.algebraMap_surjective x
      exact ⟨y, by rwa [SetLike.ext_iff.mp hr'_eq y, Ideal.mem_comap], rfl⟩
  have : IsLocalization (r'.primeCompl.map (algebraMap P.Ring S)) Sq := by
    rw [hr'_compl]; infer_instance
  let φ_Sq : Ar →+* Sq := IsLocalization.map Sq (algebraMap P.Ring S)
    (hr'_compl.symm ▸ r'.primeCompl.le_comap_map)
  have hφ_Sq_surj : Function.Surjective φ_Sq :=
    IsLocalization.map_surjective_of_surjective _ _ _ P.algebraMap_surjective
  have hφ_Sq_ker : RingHom.ker φ_Sq =
      (Ideal.ofList ((List.ofFn P.relation).map (algebraMap P.Ring Ar)) • ⊤ : Submodule Ar Ar) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top,
      IsLocalization.ker_map (S := Ar) Sq (algebraMap P.Ring S) hr'_compl, hker_rel,
      Ideal.map_ofList]
  let φ_Sq_alg : Ar →ₐ[R] Sq :=
    { φ_Sq with
      commutes' r := by
        rw [IsScalarTower.algebraMap_apply R P.Ring Ar, IsScalarTower.algebraMap_apply R S Sq]
        change IsLocalization.map Sq (algebraMap P.Ring S) _ (algebraMap P.Ring Ar _) = _
        rw [IsLocalization.map_eq, ← IsScalarTower.algebraMap_apply R P.Ring S] }
  let e_Sq : (Ar ⧸ RingHom.ker φ_Sq_alg) ≃ₐ[R] Sq :=
    Ideal.quotientKerAlgEquivOfSurjective hφ_Sq_surj
  let e_eq : (Ar ⧸ (Ideal.ofList ((List.ofFn P.relation).map (algebraMap P.Ring Ar)) • ⊤ :
      Submodule Ar Ar)) ≃ₗ[R] (Ar ⧸ RingHom.ker φ_Sq_alg) :=
    (Submodule.quotEquivOfEq _ _ hφ_Sq_ker.symm).restrictScalars R
  exact .of_linearEquiv (e_eq ≪≫ₗ e_Sq.toLinearEquiv).symm

/-- Over a Noetherian commutative ring `R`, let `P : Algebra.Presentation R S ι (Fin c)` be a
finite presentation with `Nat.card ι = n + c`, and let `q` be a prime ideal of `S` lying over
`p = q.comap (algebraMap R S)`. Assuming `ringKrullDim (p.Fiber S) ≤ n` at that single prime `p`,
the images of `List.ofFn P.relation` form a regular sequence in
`Localization.AtPrime (q.comap (algebraMap P.Ring S))` and `Localization.AtPrime q` is flat over
`R`. -/
theorem isRegular_and_flat_localization_of_isNoetherianRing {R S ι : Type*} [CommRing R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S] [Finite ι] {n c : ℕ}
    (P : Presentation R S ι (Fin c)) (hcard : Nat.card ι = n + c) (q : Ideal S) [q.IsPrime]
    (hfib : ringKrullDim ((q.comap (algebraMap R S)).Fiber S) ≤ n) :
    IsRegular (Localization.AtPrime (q.comap (algebraMap P.Ring S)))
      ((List.ofFn P.relation).map
        (algebraMap P.Ring (Localization.AtPrime (q.comap (algebraMap P.Ring S))))) ∧
    Module.Flat R (Localization.AtPrime q) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let p : Ideal R := q.comap (algebraMap R S)
  have : p.IsPrime := Ideal.IsPrime.comap _
  have : IsNoetherianRing P.Ring := MvPolynomial.isNoetherianRing
  obtain ⟨Q', _, hQ'_comap, hweak_Q'⟩ := exists_fiber_prime_isWeaklyRegular P hcard q hfib
  set r' : Ideal P.Ring :=
    Q'.comap (Algebra.TensorProduct.includeRight : P.Ring →ₐ[R] p.Fiber P.Ring)
  let Rp := Localization.AtPrime p
  let Ar := Localization.AtPrime r'
  let : Algebra Rp Ar := Localization.AtPrime.algebraOfLiesOver p r'
  have : IsLocalHom (algebraMap Rp Ar) := Localization.isLocalHom_localRingHom _ _ _ _
  have : IsNoetherianRing Rp := IsLocalization.isNoetherianRing p.primeCompl Rp inferInstance
  have : IsNoetherianRing Ar := IsLocalization.isNoetherianRing r'.primeCompl Ar inferInstance
  have hmax_Ar : ((maximalIdeal Rp).map (algebraMap Rp Ar) • ⊤ : Submodule Ar Ar) =
      p.map (algebraMap R Ar) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq, smul_eq_mul, Ideal.mul_top]
  have hweak_Ar_closed : IsWeaklyRegular
      (Ar ⧸ ((maximalIdeal Rp).map (algebraMap Rp Ar) • ⊤ : Submodule Ar Ar))
      ((List.ofFn P.relation).map (algebraMap P.Ring Ar)) := by
    have hlist : (List.ofFn P.relation).map (algebraMap P.Ring Ar) =
        List.ofFn fun i ↦ algebraMap P.Ring Ar (P.relation i) := by
      rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]; rfl
    rw [hmax_Ar, hlist]
    exact isWeaklyRegular_quotient_map_atPrime p Q' P.relation hweak_Q'
  have hker_rel : RingHom.ker (algebraMap P.Ring S) = Ideal.ofList (List.ofFn P.relation) :=
    (ofList_ofFn_eq_span_range P.relation).trans P.span_range_relation_eq_ker |>.symm
  have hmem_maxAr :
      ∀ r ∈ (List.ofFn P.relation).map (algebraMap P.Ring Ar), r ∈ maximalIdeal Ar := by
    intro r hr
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff Ar r', hQ'_comap]
    have hgk : algebraMap P.Ring S g = 0 := RingHom.mem_ker.mp (hker_rel ▸ Ideal.subset_span hg)
    simp [hgk]
  obtain ⟨hregAr, hflat_quot_Rp⟩ :=
    Module.Flat.isRegular_and_flat_quotient_ofList (R := Rp) (A := Ar) (N := Ar) hmem_maxAr
      hweak_Ar_closed
  have hflat_R_quot : Module.Flat R
      (Ar ⧸ (Ideal.ofList ((List.ofFn P.relation).map (algebraMap P.Ring Ar)) • ⊤ :
        Submodule Ar Ar)) := .trans R Rp _
  exact ⟨cast_isRegular_atPrime (List.ofFn P.relation) hQ'_comap hregAr,
    flat_localization_of_flat_quotient_atPrime P q r' hQ'_comap hflat_R_quot⟩

private lemma flat_localization_baseChange {R₀ R S₀ : Type*} [CommRing R₀] [CommRing R]
    [CommRing S₀] [Algebra R₀ R] [Algebra R₀ S₀] (q' : Ideal (R ⊗[R₀] S₀)) [q'.IsPrime]
    (hflat₀ : Module.Flat R₀
      (Localization.AtPrime
        (q'.comap (Algebra.TensorProduct.includeRight : S₀ →ₐ[R₀] R ⊗[R₀] S₀)))) :
    Module.Flat R (Localization.AtPrime q') := by
  let q₀ := q'.comap (Algebra.TensorProduct.includeRight : S₀ →ₐ[R₀] R ⊗[R₀] S₀)
  have : Module.Flat R₀ (Localization.AtPrime q₀) := hflat₀
  have : Module.Flat R (R ⊗[R₀] Localization.AtPrime q₀) := inferInstance
  let B₀ := R ⊗[R₀] S₀
  let L₀ := R ⊗[R₀] Localization.AtPrime q₀
  let g : B₀ →ₐ[R] L₀ :=
    Algebra.TensorProduct.map (AlgHom.id R R)
      (IsScalarTower.toAlgHom R₀ S₀ (Localization.AtPrime q₀))
  let : Algebra B₀ L₀ := g.toRingHom.toAlgebra
  have : IsScalarTower R B₀ L₀ := .of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have : IsLocalization
      (q₀.primeCompl.map (Algebra.TensorProduct.includeRight : S₀ →ₐ[R₀] B₀)) L₀ :=
    IsLocalization.tensorProduct_tensorProduct_right R₀ R q₀.primeCompl (Localization.AtPrime q₀)
      (RingHom.ext fun x ↦ by
        change g (1 ⊗ₜ[R₀] x) = 1 ⊗ₜ[R₀] algebraMap S₀ (Localization.AtPrime q₀) x
        rw [Algebra.TensorProduct.map_tmul]; rfl)
  have hsub : q₀.primeCompl.map (Algebra.TensorProduct.includeRight : S₀ →ₐ[R₀] B₀) ≤
      q'.primeCompl := by rintro _ ⟨s₀, hs₀, rfl⟩; exact hs₀
  let : Algebra L₀ (Localization.AtPrime q') :=
    IsLocalization.localizationAlgebraOfSubmonoidLe L₀ (Localization.AtPrime q') _ q'.primeCompl
      hsub
  have : IsScalarTower B₀ L₀ (Localization.AtPrime q') :=
    IsLocalization.localization_isScalarTower_of_submonoid_le L₀ (Localization.AtPrime q') _
      q'.primeCompl hsub
  have : IsScalarTower R B₀ (Localization.AtPrime q') := inferInstance
  have : IsScalarTower R L₀ (Localization.AtPrime q') :=
    IsScalarTower.to₁₃₄ R B₀ L₀ (Localization.AtPrime q')
  have : IsLocalization (q'.primeCompl.map (algebraMap B₀ L₀)) (Localization.AtPrime q') :=
    IsLocalization.isLocalization_of_submonoid_le L₀ (Localization.AtPrime q') _ q'.primeCompl hsub
  have : Module.Flat L₀ (Localization.AtPrime q') :=
    IsLocalization.flat (Localization.AtPrime q') (q'.primeCompl.map (algebraMap B₀ L₀))
  exact Module.Flat.trans R L₀ (Localization.AtPrime q')

private lemma flat_of_forall_atPrime_baseChange (R₀ R S₀ : Type*) [CommRing R₀] [CommRing R]
    [CommRing S₀] [Algebra R₀ R] [Algebra R₀ S₀]
    (H : ∀ (q' : Ideal (R ⊗[R₀] S₀)) [q'.IsMaximal],
      Module.Flat R₀
        (Localization.AtPrime
          (q'.comap (Algebra.TensorProduct.includeRight : S₀ →ₐ[R₀] R ⊗[R₀] S₀)))) :
    Module.Flat R (R ⊗[R₀] S₀) :=
  let B₀ := R ⊗[R₀] S₀
  Module.flat_of_isLocalized_maximal B₀ B₀
    (fun (q' : Ideal B₀) _ ↦ Localization.AtPrime q')
    (fun (q' : Ideal B₀) _ ↦ Algebra.linearMap B₀ (Localization.AtPrime q'))
    fun q' hq' ↦ by
      have : q'.IsPrime := hq'.isPrime
      exact flat_localization_baseChange q' (H q')

private lemma ringKrullDim_fiber_le_of_baseChange {R₀ R S₀ S : Type*} [CommRing R₀] [CommRing R]
    [CommRing S₀] [CommRing S] [Algebra R₀ R] [Algebra R₀ S₀] [Algebra R S]
    [FiniteType R₀ S₀] {n : ℕ} (eS : R ⊗[R₀] S₀ ≃ₐ[R] S)
    (q' : Ideal (R ⊗[R₀] S₀)) [q'.IsPrime]
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) :
    let q₀ : Ideal S₀ := q'.comap (Algebra.TensorProduct.includeRight : S₀ →ₐ[R₀] R ⊗[R₀] S₀)
    have : q₀.IsPrime := Ideal.IsPrime.comap _
    let p₀ : Ideal R₀ := q₀.comap (algebraMap R₀ S₀)
    have : p₀.IsPrime := Ideal.IsPrime.comap _
    ringKrullDim (p₀.Fiber S₀) ≤ n := by
  intro q₀ _ p₀ _
  let p : Ideal R := q'.comap (algebraMap R (R ⊗[R₀] S₀))
  have : p.IsPrime := Ideal.IsPrime.comap _
  have hp₀_eq : p.comap (algebraMap R₀ R) = p₀ := by
    ext r₀
    simp only [p, p₀, q₀, Ideal.mem_comap]
    rw [← IsScalarTower.algebraMap_apply R₀ R (R ⊗[R₀] S₀), AlgHom.commutes]
  let ι_κ : p₀.ResidueField →ₐ[R₀] p.ResidueField :=
    Ideal.ResidueField.mapₐ p₀ p (Algebra.ofId R₀ R) hp₀_eq.symm
  let : Algebra p₀.ResidueField p.ResidueField := ι_κ.toRingHom.toAlgebra
  have : IsScalarTower R₀ p₀.ResidueField p.ResidueField :=
    .of_algebraMap_eq fun r₀ ↦ (ι_κ.commutes r₀).symm
  let e₁ : p.ResidueField ⊗[p₀.ResidueField] p₀.Fiber S₀ ≃ₐ[p.ResidueField]
      p.ResidueField ⊗[R₀] S₀ :=
    Algebra.TensorProduct.cancelBaseChange R₀ p₀.ResidueField p.ResidueField p.ResidueField S₀
  let e₂ : p.Fiber (R ⊗[R₀] S₀) ≃ₐ[p.ResidueField] p.ResidueField ⊗[R₀] S₀ :=
    Algebra.TensorProduct.cancelBaseChange R₀ R p.ResidueField p.ResidueField S₀
  let e₃ : p.Fiber (R ⊗[R₀] S₀) ≃ₐ[R] p.Fiber S := Algebra.TensorProduct.congr .refl eS
  rw [← TauCeti.ringKrullDim_tensorProduct_field_of_finiteType (k := p₀.ResidueField)
      p.ResidueField (p₀.Fiber S₀),
    ringKrullDim_eq_of_ringEquiv e₁.toRingEquiv,
    ← ringKrullDim_eq_of_ringEquiv e₂.toRingEquiv,
    ringKrullDim_eq_of_ringEquiv e₃.toRingEquiv]
  exact hfib p

private lemma exists_noetherian_subalgebra_presentation.{u, v} {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] {m c : ℕ} (P' : Presentation R S (Fin m) (Fin c)) :
    ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : IsNoetherianRing R₀) (_ : Algebra R₀ R)
      (S₀ : Type u) (_ : CommRing S₀) (_ : Algebra R₀ S₀),
      Nonempty (Presentation R₀ S₀ (Fin m) (Fin c)) ∧
      Nonempty (R ⊗[R₀] S₀ ≃ₐ[R] S) := by
  classical
  let coeffsSet : Set R := ⋃ j : Fin c, ((P'.relation j).coeffs : Set R)
  have hcoeffs_fin : coeffsSet.Finite := Set.finite_iUnion fun j ↦ Finset.finite_toSet _
  let R₀ : Subalgebra ℤ R := Algebra.adjoin ℤ coeffsSet
  have : Algebra.FiniteType ℤ R₀ := Algebra.FiniteType.adjoin_of_finite hcoeffs_fin
  have : IsNoetherianRing R₀ := Algebra.FiniteType.isNoetherianRing ℤ R₀
  have hcoeff_mem (j : Fin c) (d : Fin m →₀ ℕ) : (P'.relation j).coeff d ∈ R₀ := by
    by_cases hd : (P'.relation j).coeff d = 0
    · rw [hd]; exact R₀.zero_mem
    · refine Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨j, ?_⟩)
      exact MvPolynomial.mem_coeffs_iff.mpr ⟨d, MvPolynomial.mem_support_iff.mpr hd, rfl⟩
  let f₀ : Fin c → MvPolynomial (Fin m) R₀ := fun j ↦
    ∑ d ∈ (P'.relation j).support,
      MvPolynomial.monomial d ⟨(P'.relation j).coeff d, hcoeff_mem j d⟩
  have hf₀ (j : Fin c) : MvPolynomial.map (algebraMap R₀ R) (f₀ j) = P'.relation j := by
    simp only [f₀, map_sum, MvPolynomial.map_monomial]
    exact (P'.relation j).as_sum.symm
  let S₀ := MvPolynomial (Fin m) R₀ ⧸ Ideal.span (Set.range f₀)
  let P₀ : Presentation R₀ S₀ (Fin m) (Fin c) := Presentation.naive
  have hrel_eq : (P₀.baseChange R).relation = P'.relation :=
    funext fun j ↦ by simpa [P₀] using hf₀ j
  have hker_eq : (P₀.baseChange R).ker = P'.ker := by
    rw [← (P₀.baseChange R).span_range_relation_eq_ker, ← P'.span_range_relation_eq_ker, hrel_eq]
  let eS : R ⊗[R₀] S₀ ≃ₐ[R] S :=
    ((P₀.baseChange R).quotientEquiv.restrictScalars R).symm.trans
      ((Ideal.quotientEquivAlgOfEq R hker_eq).trans (P'.quotientEquiv.restrictScalars R))
  exact ⟨R₀, inferInstance, inferInstance, inferInstance, S₀, inferInstance, inferInstance,
    ⟨P₀⟩, ⟨eS⟩⟩

/-- **Unconditional miracle flatness for complete-intersection presentations.** Let `R` be any
commutative ring and `P : Algebra.Presentation R S ι σ` (`[Finite ι] [Finite σ]`) a finite
presentation with `Nat.card ι = n + Nat.card σ`. If every prime fibre `p.Fiber S` has Krull
dimension at most `n`, then `S` is flat over `R`. -/
theorem flat_of_ringKrullDim_fiber_le {R S ι σ : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Finite ι] [Finite σ] {n : ℕ} (P : Presentation R S ι σ) (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) :
    Module.Flat R S := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofFinite σ
  let m := Fintype.card ι
  let c := Fintype.card σ
  let P' : Presentation R S (Fin m) (Fin c) :=
    P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm
  have hmc : Nat.card (Fin m) = n + c := by
    rw [Nat.card_fin]; simpa only [m, c, ← Nat.card_eq_fintype_card] using hP
  obtain ⟨R₀, _, _, _, S₀, _, _, ⟨P₀⟩, ⟨eS⟩⟩ := exists_noetherian_subalgebra_presentation P'
  have := P₀.finitePresentation_of_isFinite
  suffices Module.Flat R (R ⊗[R₀] S₀) from .of_linearEquiv eS.symm.toLinearEquiv
  refine flat_of_forall_atPrime_baseChange R₀ R S₀ fun q' hq'_max ↦ ?_
  have : q'.IsPrime := hq'_max.isPrime
  let q₀ : Ideal S₀ := q'.comap (Algebra.TensorProduct.includeRight : S₀ →ₐ[R₀] R ⊗[R₀] S₀)
  have : q₀.IsPrime := Ideal.IsPrime.comap _
  exact (P₀.isRegular_and_flat_localization_of_isNoetherianRing hmc q₀
    (ringKrullDim_fiber_le_of_baseChange eS q' hfib)).2

/-- A finite presentation `P : Algebra.Presentation R S ι σ` with `Nat.card ι = n + Nat.card σ`
whose prime fibres all have Krull dimension at most `n` exhibits `S` as standard syntomic of
relative dimension `n` over `R`, with flatness deduced automatically via miracle flatness. -/
theorem isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le {R S ι σ : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Finite ι] [Finite σ] {n : ℕ}
    (P : Presentation R S ι σ) (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) :
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R S := by
  have : Module.Flat R S := P.flat_of_ringKrullDim_fiber_le hP hfib
  have hci : IsRelativeCompleteIntersection n R S :=
    P.isRelativeCompleteIntersection_of_ringKrullDim_fiber_le hP hfib
  exact P.isStandardSyntomicOfRelativeDimension hP fun p _ _ ↦ hci.ringKrullDim_fiber p

end Algebra.Presentation

namespace Algebra

/-- Over any commutative ring `R`, an `R`-algebra `S` is a relative global complete intersection of
relative dimension `n` if and only if it is standard syntomic of relative dimension `n`: flatness
over `R` is automatic from the presentation and fibre-dimension conditions. -/
theorem isRelativeCompleteIntersection_iff_isStandardSyntomicOfRelativeDimension (n : ℕ)
    (R : Type*) (S : Type*) [CommRing R] [CommRing S] [Algebra R S] :
    IsRelativeCompleteIntersection n R S ↔
      TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R S := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨h.exists_presentation, h.ringKrullDim_fiber⟩⟩
  obtain ⟨ι, σ, _, _, P, hP⟩ := h.exists_presentation
  exact P.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le hP h.ringKrullDim_fiber_le

end Algebra
