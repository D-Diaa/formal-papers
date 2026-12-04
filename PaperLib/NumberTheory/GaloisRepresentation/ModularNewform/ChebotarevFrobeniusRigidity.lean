module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs

import PaperLib.NumberTheory.GaloisRepresentation.UnramifiedFrobenius
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev

/-!
# Krull Chebotarev Density of Good Frobenius Elements and Determinant-Parity Rigidity

For every positive modulus `M ≥ 1`, this module proves that the set `goodArithFrobSet M` of global
arithmetic Frobenius automorphisms in `Gal(ℚ̄/ℚ)` at primes above `ℓ ∤ M` is dense in the Krull
topology on `Gal(ℚ̄/ℚ)`, and deduces global character and determinant rigidity together with
automatic total oddness for continuous `GL₂` Galois representations over Hausdorff topological
rings:

1. **Global Krull Chebotarev density (`dense_goodArithFrobSet`)**: in every finite Galois
   quotient `Gal(E/ℚ)`, Chebotarev's density theorem produces infinitely many unramified primes in
   each conjugacy class, hence an unramified prime `ℓ ∤ M` realizing `τ₀|_E` at a prime `𝔓` of
   `𝓞 E`; Going-Up to `Q ◁ 𝓞_ℚ̄` and uniqueness of Frobenius at the unramified prime `𝔓` yield a
   global arithmetic Frobenius `σ ∈ goodArithFrobSet M` in `τ₀ · Gal(ℚ̄/E)`.
2. **Global determinant, character, and total-oddness rigidity**: over any Hausdorff topological
   commutative ring `A`, any entrywise continuous `GL₂(A)` representation whose good-prime
   Frobenius determinants match a continuous character `η : Gal(ℚ̄/ℚ) →* Aˣ` satisfies
   `det ρ(g) = η(g)` for all `g ∈ Gal(ℚ̄/ℚ)`, and is automatically totally odd whenever `η(c) = -1`
   on archimedean complex conjugations.

## Main results

* `ChebotarevFrobeniusRigidity.dense_goodArithFrobSet`: `goodArithFrobSet M` is dense in
  `Gal(ℚ̄/ℚ)` for every `M` with `[NeZero M]`.
* `ChebotarevFrobeniusRigidity.trace_eq_of_eqOn_goodArithFrobSet`: global trace rigidity for
  entrywise continuous `GL₂(A)` representations agreeing on `goodArithFrobSet M`.
* `ChebotarevFrobeniusRigidity.det_eq_and_isTotallyOdd_of_goodArithFrobSet`: global determinant
  identity and automatic `IsTotallyOddRep` transfer from `goodArithFrobSet M`.
* `ChebotarevFrobeniusRigidity.chebotarev_det_and_oddness_of_goodArithFrob`: combined Krull
  Frobenius density, global determinant rigidity, and total-oddness transfer theorem.

## References

* J. Neukirch, *Algebraic Number Theory*, Springer (1999), Chapter VII, §13.
* J.-P. Serre, *Abelian ℓ-Adic Representations and Elliptic Curves*, W. A. Benjamin (1968), Ch. I.
* P. Deligne, *Formes modulaires et représentations ℓ-adiques*, Séminaire Bourbaki, Exp. 355,
  Lecture Notes in Math. **179**, Springer (1971), 139–172.
-/

public section

open IsDedekindDomain Matrix PaperLib.GaloisRepresentation.ModularNewform
open scoped MatrixGroups NumberField Topology

namespace PaperLib.GaloisRepresentation.ModularNewform.ChebotarevFrobeniusRigidity

/-! ### 1. Base-Ring Comparison Between `𝓞 ℚ` and `ℤ` for Arithmetic Frobenius -/

private theorem quotient_under_ringOfIntegers_rat_card_eq {R : Type*} [CommRing R]
    [Algebra (𝓞 ℚ) R] (I : Ideal R) :
    Nat.card (𝓞 ℚ ⧸ I.under (𝓞 ℚ)) = Nat.card (ℤ ⧸ I.under ℤ) := by
  let e : 𝓞 ℚ ≃+* ℤ := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hmem : ∀ x : 𝓞 ℚ, x ∈ I.under (𝓞 ℚ) ↔ e x ∈ I.under ℤ := by
    intro x
    rw [Ideal.mem_under, Ideal.mem_under]
    have hx : algebraMap ℤ (𝓞 ℚ) (e x) = x := by
      have hsymm : e.symm (e x) = algebraMap ℤ (𝓞 ℚ) (e x) := map_intCast e.symm (e x)
      exact hsymm.symm.trans (e.symm_apply_apply x)
    have hmap : algebraMap ℤ R (e x) = algebraMap (𝓞 ℚ) R x := by
      rw [IsScalarTower.algebraMap_apply ℤ (𝓞 ℚ) R, hx]
    rw [hmap]
  have hmap_eq : I.under ℤ = Ideal.map (e : 𝓞 ℚ →+* ℤ) (I.under (𝓞 ℚ)) := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective (e : 𝓞 ℚ →+* ℤ) e.surjective]
    refine ⟨fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩, ?_⟩
    · rw [hmem, e.apply_symm_apply]
      exact hy
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).mp hx
  exact Nat.card_congr (Ideal.quotientEquiv (I.under (𝓞 ℚ)) (I.under ℤ) e hmap_eq).toEquiv

private theorem isArithFrobAt_ringOfIntegers_rat_iff_int {E : Type*} [Field E] [Algebra ℚ E]
    (𝔓 : Ideal (𝓞 E)) (τ : E ≃ₐ[ℚ] E) :
    IsArithFrobAt (𝓞 ℚ) τ 𝔓 ↔ IsArithFrobAt ℤ τ 𝔓 := by
  have hcard : Nat.card (𝓞 ℚ ⧸ 𝔓.under (𝓞 ℚ)) = Nat.card (ℤ ⧸ 𝔓.under ℤ) :=
    quotient_under_ringOfIntegers_rat_card_eq 𝔓
  refine forall_congr' fun x ↦ ?_
  rw [MulSemiringAction.toAlgHom_apply, MulSemiringAction.toAlgHom_apply, hcard]

private theorem under_int_eq_span_primesEquiv (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.under ℤ = Ideal.span {(((Rat.HeightOneSpectrum.primesEquiv v).1 : ℕ) : ℤ)} := by
  change v.asIdeal.under ℤ = Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℕ) : ℤ)}
  rw [Rat.HeightOneSpectrum.span_natGenerator v]
  ext z
  rw [Ideal.mem_under]
  have hz : (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) (algebraMap ℤ (𝓞 ℚ) z) = z :=
    map_intCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) z
  conv_rhs => rw [← hz]
  exact (Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))).symm

private theorem restrictNormal_isArithFrobAt_int
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [Normal ℚ E]
    {Q : Ideal (𝓞 (AlgebraicClosure ℚ))}
    {σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    IsArithFrobAt ℤ (σ.restrictNormal E) (Q.under (𝓞 E)) := by
  have hcard : Nat.card (ℤ ⧸ (Q.under (𝓞 E)).under ℤ) = Nat.card (ℤ ⧸ Q.under ℤ) := by
    rw [Ideal.under_under]
  intro x
  rw [MulSemiringAction.toAlgHom_apply, Ideal.mem_under, map_sub, map_pow, hcard,
    NumberField.algebraMap_restrictNormal_smul]
  exact hσ (algebraMap (𝓞 E) (𝓞 (AlgebraicClosure ℚ)) x)

/-! ### 2. Krull Chebotarev Density of `goodArithFrobSet M` -/

/-- For every nonzero modulus `M`, the set `goodArithFrobSet M` of global arithmetic Frobenius
elements above primes `ℓ ∤ M` is dense in `Gal(ℚ̄/ℚ)`. -/
theorem dense_goodArithFrobSet (M : ℕ) [NeZero M] :
    Dense (goodArithFrobSet M) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨τ₀, hτ₀⟩
  let W : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) := {g | τ₀ * g ∈ U}
  have hW_nhds : W ∈ 𝓝 1 :=
    (hU.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa [W] using hτ₀)
  obtain ⟨E, hfin, hnorm, hsubW⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal ℚ (AlgebraicClosure ℚ) W).mp hW_nhds
  let _ : NumberField E := ⟨⟩
  let _ : IsGalois ℚ E := { to_isSeparable := inferInstance, to_normal := hnorm }
  let τbar : E ≃ₐ[ℚ] E := τ₀.restrictNormal E
  have hinf : (NumberField.Chebotarev.frobeniusPrimeSet ℚ E (ConjClasses.mk τbar)).Infinite :=
    NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ E (ConjClasses.mk τbar)
  let badSet : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | (Rat.HeightOneSpectrum.primesEquiv v).1 ∣ M}
  have hbad_fin : badSet.Finite := by
    have hinj : Function.Injective
        (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v).1) :=
      Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective
    refine ((Nat.divisors M).finite_toSet.preimage hinj.injOn).subset fun v hv ↦ ?_
    exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hv, NeZero.ne M⟩)
  obtain ⟨v, hv_frob, hv_not_bad⟩ := (hinf.sdiff hbad_fin).nonempty
  set ℓ : ℕ := (Rat.HeightOneSpectrum.primesEquiv v).1
  have hℓ : ℓ.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have hℓM : ¬ ℓ ∣ M := hv_not_bad
  obtain ⟨𝔓, hτbar_frob⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv_frob
  let P_id : Ideal (𝓞 E) := 𝔓.1
  let _ : P_id.IsPrime := 𝔓.2.1
  let _ : P_id.LiesOver v.asIdeal := 𝔓.2.2
  let _ : Algebra.IsUnramifiedAt (𝓞 ℚ) P_id :=
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hv_frob P_id
  have hker : RingHom.ker (algebraMap (𝓞 E) (𝓞 (AlgebraicClosure ℚ))) ≤ P_id := by
    intro x hx
    have hxE : (x : E) = 0 :=
      E.val.injective (congrArg (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
        (RingHom.mem_ker.mp hx))
    have hx0 : x = 0 := Subtype.ext hxE
    exact hx0 ▸ P_id.zero_mem
  obtain ⟨Q, hQprime, hQunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := 𝓞 (AlgebraicClosure ℚ)) P_id hker
  have hQ_lies_ℓ : Q.LiesOver (Ideal.span {(ℓ : ℤ)}) := by
    refine ⟨?_⟩
    have h1 : Q.under ℤ = P_id.under ℤ := by
      rw [← hQunder, Ideal.under_under]
    have h2 : P_id.under ℤ = v.asIdeal.under ℤ := by
      have hv_over : P_id.under (𝓞 ℚ) = v.asIdeal :=
        (Ideal.LiesOver.over (P := P_id) (p := v.asIdeal)).symm
      rw [← Ideal.under_under (B := 𝓞 ℚ), hv_over]
    rw [h1, h2, under_int_eq_span_primesEquiv v]
  obtain ⟨σ, hσ_frob⟩ := AlgebraicClosure.exists_isArithFrobAt_above_ratPrime hℓ Q
  have hσ_res_int : IsArithFrobAt ℤ (σ.restrictNormal E) P_id := by
    have hres : IsArithFrobAt ℤ (σ.restrictNormal E) (Q.under (𝓞 E)) :=
      restrictNormal_isArithFrobAt_int E hσ_frob
    rwa [hQunder] at hres
  have hσ_res_rat : IsArithFrobAt (𝓞 ℚ) (σ.restrictNormal E) P_id :=
    (isArithFrobAt_ringOfIntegers_rat_iff_int P_id (σ.restrictNormal E)).mpr hσ_res_int
  have hres_eq : σ.restrictNormal E = τbar :=
    NumberField.isArithFrobAt_eq_of_isUnramifiedAt hσ_res_rat hτbar_frob
  have hfix : τ₀⁻¹ * σ ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have h1 : (((τ₀⁻¹ * σ).restrictNormal E ⟨y, hy⟩ : E) : AlgebraicClosure ℚ) =
        (τ₀⁻¹ * σ) y :=
      AlgEquiv.restrictNormal_commutes (τ₀⁻¹ * σ) E ⟨y, hy⟩
    have hhom : (τ₀⁻¹ * σ).restrictNormal E = 1 := by
      change AlgEquiv.restrictNormalHom E (τ₀⁻¹ * σ) = 1
      rw [map_mul, map_inv]
      change (τ₀.restrictNormal E)⁻¹ * σ.restrictNormal E = 1
      rw [hres_eq]
      exact inv_mul_cancel τbar
    rw [← h1, hhom, AlgEquiv.one_apply]
  have hσU : σ ∈ U := by
    have hWmem : τ₀ * (τ₀⁻¹ * σ) ∈ U := hsubW hfix
    rwa [mul_inv_cancel_left] at hWmem
  exact ⟨σ, hσU, mem_goodArithFrobSet_of_isArithFrobAt hℓ hℓM Q hσ_frob⟩

/-! ### 3. Global Character, Determinant, and Total-Oddness Rigidity -/

private theorem continuous_matrix_trace_fin_two {X A : Type*} [TopologicalSpace X] [CommRing A]
    [TopologicalSpace A] [ContinuousAdd A] {M : X → Matrix (Fin 2) (Fin 2) A}
    (hM : Continuous M) :
    Continuous (fun x ↦ (M x).trace) := by
  have hfn : (fun x ↦ (M x).trace) = (fun x ↦ M x 0 0 + M x 1 1) := by
    funext x
    exact Matrix.trace_fin_two (M x)
  rw [hfn]
  exact ((continuous_apply 0).comp ((continuous_apply 0).comp hM)).add
    ((continuous_apply 1).comp ((continuous_apply 1).comp hM))

private theorem continuous_matrix_det_fin_two {X A : Type*} [TopologicalSpace X] [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] {M : X → Matrix (Fin 2) (Fin 2) A}
    (hM : Continuous M) :
    Continuous (fun x ↦ (M x).det) := by
  have hfn : (fun x ↦ (M x).det) = (fun x ↦ M x 0 0 * M x 1 1 - M x 0 1 * M x 1 0) := by
    funext x
    exact Matrix.det_fin_two (M x)
  rw [hfn]
  have c00 := (continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hM)
  have c11 := (continuous_apply (1 : Fin 2)).comp ((continuous_apply (1 : Fin 2)).comp hM)
  have c01 := (continuous_apply (1 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hM)
  have c10 := (continuous_apply (0 : Fin 2)).comp ((continuous_apply (1 : Fin 2)).comp hM)
  exact (c00.mul c11).sub (c01.mul c10)

/-- Two entrywise continuous `GL₂(A)` representations over a Hausdorff topological commutative
ring `A` whose traces agree on `goodArithFrobSet M` have identical traces on all of `Gal(ℚ̄/ℚ)`. -/
theorem trace_eq_of_eqOn_goodArithFrobSet {A : Type*} [CommRing A] [TopologicalSpace A]
    [ContinuousAdd A] [T2Space A] (M : ℕ) [NeZero M]
    {ρ₁ ρ₂ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) A}
    (hcont₁ : Continuous (fun σ ↦ (ρ₁ σ : Matrix (Fin 2) (Fin 2) A)))
    (hcont₂ : Continuous (fun σ ↦ (ρ₂ σ : Matrix (Fin 2) (Fin 2) A)))
    (heq : ∀ σ ∈ goodArithFrobSet M,
      (ρ₁ σ : Matrix (Fin 2) (Fin 2) A).trace = (ρ₂ σ : Matrix (Fin 2) (Fin 2) A).trace) :
    ∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (ρ₁ g : Matrix (Fin 2) (Fin 2) A).trace = (ρ₂ g : Matrix (Fin 2) (Fin 2) A).trace := by
  intro g
  exact congr_fun
    (Continuous.ext_on (dense_goodArithFrobSet M)
      (continuous_matrix_trace_fin_two hcont₁)
      (continuous_matrix_trace_fin_two hcont₂) heq) g

/-- Over a Hausdorff topological commutative ring `A`, any entrywise continuous `GL₂(A)`
representation whose Frobenius determinants on `goodArithFrobSet M` agree with a continuous
character `η : Gal(ℚ̄/ℚ) →* Aˣ` has global determinant `η`, and is totally odd whenever `η(c) = -1`
on archimedean complex conjugations. -/
theorem det_eq_and_isTotallyOdd_of_goodArithFrobSet {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] (M : ℕ) [NeZero M]
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) A}
    (hcont_ρ : Continuous (fun σ ↦ (ρ σ : Matrix (Fin 2) (Fin 2) A)))
    {η : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Aˣ}
    (hcont_η : Continuous (fun σ ↦ (η σ : A)))
    (hfrob : ∀ σ ∈ goodArithFrobSet M,
      (ρ σ : Matrix (Fin 2) (Fin 2) A).det = (η σ : A)) :
    (∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (ρ g : Matrix (Fin 2) (Fin 2) A).det = (η g : A)) ∧
    ((∀ c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      AlgebraicClosure.IsArchimedeanConj c → (η c : A) = -1) →
      Matrix.GeneralLinearGroup.IsTotallyOddRep
        (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ) := by
  have hdet_all : ∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (ρ g : Matrix (Fin 2) (Fin 2) A).det = (η g : A) := fun g ↦
    congr_fun
      (Continuous.ext_on (dense_goodArithFrobSet M)
        (continuous_matrix_det_fin_two hcont_ρ) hcont_η hfrob) g
  refine ⟨hdet_all, fun hodd ⟨c, hc⟩ ↦ ?_⟩
  exact (hdet_all c).trans (hodd c hc)

/-- Combined Chebotarev Krull Frobenius density, global determinant rigidity, and
total-oddness transfer theorem from `goodArithFrobSet M`. -/
theorem chebotarev_det_and_oddness_of_goodArithFrob {A : Type*} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A]
    [T2Space A] (M : ℕ) [NeZero M]
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) A}
    (hcont_ρ : Continuous (fun σ ↦ (ρ σ : Matrix (Fin 2) (Fin 2) A)))
    {η : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Aˣ}
    (hcont_η : Continuous (fun σ ↦ (η σ : A)))
    (hfrob : ∀ σ ∈ goodArithFrobSet M,
      (ρ σ : Matrix (Fin 2) (Fin 2) A).det = (η σ : A))
    (hodd : ∀ c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      AlgebraicClosure.IsArchimedeanConj c → (η c : A) = -1) :
    Dense (goodArithFrobSet M) ∧
    (∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (ρ g : Matrix (Fin 2) (Fin 2) A).det = (η g : A)) ∧
    Matrix.GeneralLinearGroup.IsTotallyOddRep
      (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ := by
  obtain ⟨hdet, htot⟩ :=
    det_eq_and_isTotallyOdd_of_goodArithFrobSet M hcont_ρ hcont_η hfrob
  exact ⟨dense_goodArithFrobSet M, hdet, htot hodd⟩

end PaperLib.GaloisRepresentation.ModularNewform.ChebotarevFrobeniusRigidity

end
