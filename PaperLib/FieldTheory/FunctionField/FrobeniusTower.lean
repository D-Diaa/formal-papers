module

public import PaperLib.FieldTheory.FunctionField.FrobeniusSingularity

/-!
# Frobenius Tower Formulae and Separability Criteria

Let `F / K` be a regular algebraic function field of one variable over a field `K` of prime
characteristic `p`, and let `P : Place K F` be a place of `F / K`. Writing `F_n = K · F^{p^n}`
for the `n`-th Frobenius pullback, `P_n = P|_{F_n}` for the restricted place, `Δ(P)` for the
`K^{1/p}`-singularity degree, and `δ(P)` for the geometric singularity degree:

* **Frobenius tower formula**: `singularityDegree P K^{p^{-n}} F^{(n)} = ∑ i < n, Δ(P_i)`,
  `δ(P) = ∑ᶠ n, Δ(P_n) = ∑' n, Δ(P_n)`, vanishing of `IsSingular P_n` when
  `p^n > min { Δ(P), 2 / (p - 1) · Δ(P) }`, and divisibility `(p - 1) ∣ 2 · δ(P)`.
* **Separability and Fanelli–Schröer / Stichtenoth criterion**: vanishing of singularity degrees for
  separable places in purely inseparable and algebraic constant extensions, and
  `P.IsSeparable ↔ Δ(P) = 0 ∧ deg(P) = deg(P_1) ↔ δ(P) = 0 ∧ deg(P) = deg(P_1)`.

## Main declarations

* `TauCeti.Place.singularityDegree_extendFrob_succ`,
  `TauCeti.Place.singularityDegree_frobConstantExt`
* `TauCeti.Place.geomSingularityDegree_eq_sum_range_of_lt`,
  `TauCeti.Place.geomSingularityDegree_eq_finsum_frobSingularityDegree`,
  `TauCeti.Place.geomSingularityDegree_eq_tsum_frobSingularityDegree`,
  `TauCeti.Place.geomSingularityDegree_restrictFrob_eq_finsum`,
  `TauCeti.Place.geomSingularityDegree_eq_frobSingularityDegree_add`,
  `TauCeti.Place.frobSingularityDegree_eq_geomSingularityDegree_sub`
* `TauCeti.Place.isSingular_restrictFrob_iff`, `TauCeti.Place.not_isSingular_restrictFrob_of_lt`,
  `TauCeti.Place.not_isSingular_restrictFrob_of_two_mul_lt`,
  `TauCeti.Place.mul_pred_dvd_two_mul_geomSingularityDegree`
* `TauCeti.Place.singularityDegree_eq_zero_of_isSeparable_of_isPurelyInseparable`,
  `TauCeti.Place.frobSingularityDegree_eq_zero_of_isSeparable`,
  `TauCeti.Place.geomSingularityDegree_eq_zero_of_isSeparable`,
  `TauCeti.Place.isSeparable_of_frobSingularityDegree_eq_zero_of_degree_eq`,
  `TauCeti.Place.isSeparable_iff_frobSingularityDegree_eq_zero_and_degree_eq`,
  `TauCeti.Place.isSeparable_iff_geomSingularityDegree_eq_zero_and_degree_eq`

## References

* A. Fanelli and S. Schröer, *Del Pezzo surfaces and Mori fiber spaces in positive characteristic*,
  Trans. Amer. Math. Soc. 373 (2020), 1775–1843.
* H. Stichtenoth, *Zur Konservativität algebraischer Funktionenkörper*, J. Reine Angew. Math. 301
  (1978), 30–45.
-/

public section

noncomputable section

open Module TauCeti
open scoped IntermediateField TensorProduct

namespace TauCeti.Place

open FunctionField

/-! ### Private zero-step Frobenius pullback transport helper -/

section FrobZeroEquiv

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime] [CharP F p]

private noncomputable def frobeniusPullbackZeroEquiv : frobeniusPullback K F p 0 ≃ₐ[K] F where
  toFun := Subtype.val
  invFun z := ⟨z, by rw [frobeniusPullback_zero]; trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem map_restrictFrob_zero (P : Place K F) :
    (P.restrictFrob p 0).map (frobeniusPullbackZeroEquiv p) = P :=
  integers_injective <| by
    ext z; rw [mem_integers_map_iff, restrictFrob_def, mem_integers_restrict_iff]; rfl

end FrobZeroEquiv

/-! ### 1. Frobenius tower formula and infinite series for `δ(P)` -/

section TowerSeries

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]

/-- The `K^{p^{-(n+1)}}`-singularity degree of the extended place `P^{(n)}` equals `Δ(P_n)`. -/
theorem singularityDegree_extendFrob_succ (hF : IsFunctionField K F) (P : Place K F) (n : ℕ) :
    let _ : IsScalarTower K (invFrobField K p n) (invFrobField K p (n + 1)) :=
      .of_algebraMap_eq fun _ ↦ rfl
    let _ : Algebra.IsIntegral (invFrobField K p n) (invFrobField K p (n + 1)) :=
      (Algebra.IsAlgebraic.tower_top (K := K) (invFrobField K p n)).isIntegral
    (P.extendFrob p hF n).singularityDegree (invFrobField K p (n + 1))
        (frobConstantExt K F p (n + 1)) =
      (P.restrictFrob p n).frobSingularityDegree p := by
  let Fn := frobeniusPullback K F p n
  have _ : IsScalarTower K (invFrobField K p n) (invFrobField K p (n + 1)) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsAlgebraic K (invFrobField K p (n + 1)) := IsPurelyInseparable.isAlgebraic _ _
  have _ : Algebra.IsIntegral (invFrobField K p n) (invFrobField K p (n + 1)) :=
    (Algebra.IsAlgebraic.tower_top (K := K) (invFrobField K p n)).isIntegral
  have _ : Algebra.IsIntegral K (invFrobField K p 1) :=
    (IsPurelyInseparable.isAlgebraic K (invFrobField K p 1)).isIntegral
  let σ : invFrobField K p n ≃+* K := invFrobFieldEquiv K p n
  let σ' : invFrobField K p (n + 1) ≃+* invFrobField K p 1 :=
    (invFrobFieldEquiv K p (n + 1)).trans (invFrobFieldEquiv K p 1).symm
  let τ : frobConstantExt K F p n ≃+* Fn := frobConstantExtEquiv K F p n
  let τ' : frobConstantExt K F p (n + 1) ≃+* frobConstantExt K Fn p 1 :=
    ((frobConstantExtEquiv K F p (n + 1)).trans
      (frobeniusPullbackAddEquiv K F p n 1).symm.toRingEquiv).trans
        (frobConstantExtEquiv K Fn p 1).symm
  have hσ_comm : ∀ c : invFrobField K p n,
      σ' (algebraMap (invFrobField K p n) (invFrobField K p (n + 1)) c) =
        algebraMap K (invFrobField K p 1) (σ c) := fun c ↦ by
    apply (invFrobFieldEquiv K p 1).injective
    dsimp only [σ', RingEquiv.trans_apply]
    rw [RingEquiv.apply_symm_apply, invFrobFieldEquiv_algebraMap, pow_one]
    apply (PerfectClosure.of K p).injective
    rw [of_invFrobFieldEquiv, map_pow, of_invFrobFieldEquiv, pow_succ, pow_mul]; rfl
  have hk'_comm : ∀ c : invFrobField K p (n + 1),
      τ' (algebraMap (invFrobField K p (n + 1)) (frobConstantExt K F p (n + 1)) c) =
        algebraMap (invFrobField K p 1) (frobConstantExt K Fn p 1) (σ' c) := fun c ↦ by
    dsimp only [τ', σ', RingEquiv.trans_apply]
    rw [frobConstantExtEquiv_algebraMap_invFrobField]
    apply (frobConstantExtEquiv K Fn p 1).injective
    rw [RingEquiv.apply_symm_apply, frobConstantExtEquiv_algebraMap_invFrobField,
      RingEquiv.apply_symm_apply]
    exact (frobeniusPullbackAddEquiv K F p n 1).symm.commutes (invFrobFieldEquiv K p (n + 1) c)
  have hFF'_comm : ∀ x : frobConstantExt K F p n,
      τ' (algebraMap (frobConstantExt K F p n) (frobConstantExt K F p (n + 1)) x) =
        algebraMap Fn (frobConstantExt K Fn p 1) (τ x) := fun x ↦ by
    apply (frobConstantExtEquiv K Fn p 1).injective
    dsimp only [τ', RingEquiv.trans_apply]
    rw [RingEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [coe_frobConstantExtEquiv_algebraMap, pow_one]
    apply Subtype.ext
    rw [AlgEquiv.coe_toRingEquiv, coe_frobeniusPullbackAddEquiv_symm, IntermediateField.coe_pow]
    apply (PerfectClosure.of F p).injective
    rw [of_frobConstantExtEquiv, map_pow, of_frobConstantExtEquiv, ← pow_mul, ← pow_succ]; rfl
  have heq := singularityDegree_equivOfRingEquiv σ σ' τ τ'
    (frobConstantExtEquiv_algebraMap_invFrobField K F p n) hk'_comm hFF'_comm (P.extendFrob p hF n)
  rw [map_extendFrob_eq_restrictFrob p hF P n] at heq
  exact heq.symm.trans (frobSingularityDegree_def p (P.restrictFrob p n)).symm

/-- For every `n : ℕ`, the `K^{p^{-n}}`-singularity degree of `P` equals
`∑ i ∈ Finset.range n, Δ(P_i)`. -/
theorem singularityDegree_frobConstantExt [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F) (P : Place K F) (n : ℕ) :
    P.singularityDegree (invFrobField K p n) (frobConstantExt K F p n) =
      ∑ i ∈ Finset.range n, (P.restrictFrob p i).frobSingularityDegree p := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    let e0 : invFrobField K p 0 ≃ₐ[K] K :=
      (IntermediateField.equivOfEq (invFrobField_zero K p)).trans
        (IntermediateField.botEquiv K (PerfectClosure K p))
    have _ : Algebra.IsSeparable K (invFrobField K p 0) := AlgEquiv.Algebra.isSeparable e0.symm
    exact P.singularityDegree_eq_zero_of_isSeparable hex
      (constantCompositum_frobConstantExt_eq_top K F p 0)
  | succ n ih =>
    have _ : IsScalarTower K (invFrobField K p n) (invFrobField K p (n + 1)) :=
      .of_algebraMap_eq fun _ ↦ rfl
    have _ : Algebra.IsAlgebraic K (invFrobField K p n) := IsPurelyInseparable.isAlgebraic _ _
    have _ : Algebra.IsAlgebraic K (invFrobField K p (n + 1)) :=
      IsPurelyInseparable.isAlgebraic _ _
    have htw := P.singularityDegree_tower_of_isAlgebraic
      (L := invFrobField K p n) (FL := frobConstantExt K F p n)
      (k' := invFrobField K p (n + 1)) (F' := frobConstantExt K F p (n + 1))
      hF hex (constantCompositum_frobConstantExt_eq_top K F p n)
      (constantCompositum_frobConstantExt_eq_top K F p (n + 1))
    dsimp only at htw
    have hfib : {Q : Place (invFrobField K p n) (frobConstantExt K F p n) | Q.restrict K F = P} =
        {P.extendFrob p hF n} := Set.ext fun Q ↦
      ⟨fun hQ ↦ eq_extendFrob_of_restrict_eq p hF hQ, fun hQ ↦ hQ ▸ restrict_extendFrob p hF P n⟩
    rw [hfib, finsum_mem_singleton, singularityDegree_extendFrob_succ p hF P n, ih] at htw
    rw [htw, Finset.sum_range_succ]

private theorem singularityDegree_congr_constant {k₁ k₂ F₁ F₂ : Type*} [Field k₁] [Field k₂]
    [Field F₁] [Field F₂] [Algebra K k₁] [Algebra K k₂] [Algebra K F₁] [Algebra K F₂]
    [Algebra k₁ F₁] [Algebra k₂ F₂] [IsScalarTower K k₁ F₁] [IsScalarTower K k₂ F₂]
    [Algebra.IsAlgebraic K k₁] [Algebra.IsAlgebraic K k₂]
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    [Algebra F F₁] [Algebra F F₂] [IsScalarTower K F F₁] [IsScalarTower K F F₂]
    (h1 : constantCompositum F k₁ F₁ = ⊤) (h2 : constantCompositum F k₂ F₂ = ⊤)
    (σ : k₁ ≃ₐ[K] k₂) (P : Place K F) :
    P.singularityDegree k₁ F₁ = P.singularityDegree k₂ F₂ := by
  let p1 := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F₁)
    (IsScalarTower.toAlgHom K k₁ F₁)
  let p2 := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F₂)
    (IsScalarTower.toAlgHom K k₂ F₂)
  let e1 : F ⊗[K] k₁ ≃ₐ[K] F₁ :=
    AlgEquiv.ofBijective p1 (productMap_bijective_of_isGeometricallyReduced (F' := F₁) hex h1)
  let e2 : F ⊗[K] k₂ ≃ₐ[K] F₂ :=
    AlgEquiv.ofBijective p2 (productMap_bijective_of_isGeometricallyReduced (F' := F₂) hex h2)
  let eT : F ⊗[K] k₁ ≃ₐ[K] F ⊗[K] k₂ :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[K] F) σ
  let τ : F₁ ≃ₐ[K] F₂ := (e1.symm.trans eT).trans e2
  have hF_comm : ∀ x : F, τ (algebraMap F F₁ x) = algebraMap F F₂ x := fun x ↦ by
    have hx : algebraMap F F₁ x = e1 (x ⊗ₜ[K] 1) := by
      simp [e1, p1, Algebra.TensorProduct.productMap_apply_tmul]
    rw [hx]; simp [τ, eT, e2, p2, Algebra.TensorProduct.productMap_apply_tmul]
  have hk_comm : ∀ c : k₁, τ (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (σ c) := fun c ↦ by
    have hc : algebraMap k₁ F₁ c = e1 (1 ⊗ₜ[K] c) := by
      simp [e1, p1, Algebra.TensorProduct.productMap_apply_tmul]
    rw [hc]; simp [τ, eT, e2, p2, Algebra.TensorProduct.productMap_apply_tmul]
  have hcomm0 : ∀ c : K,
      (RingEquiv.refl F) (algebraMap K F c) = algebraMap K F ((RingEquiv.refl K) c) := fun _ ↦ rfl
  have heq := singularityDegree_equivOfRingEquiv (RingEquiv.refl K) σ.toRingEquiv
    (RingEquiv.refl F) τ.toRingEquiv hcomm0 hk_comm hF_comm P
  have hP : equivOfRingEquiv (RingEquiv.refl K) (RingEquiv.refl F) hcomm0 P = P :=
    integers_injective <| by
      ext z; rw [mem_integers_iff, mem_integers_iff, valuation_equivOfRingEquiv]; rfl
  rw [hP] at heq; exact heq.symm

private noncomputable def perfectClosureEquiv (Kbar : Type*) [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] :
    PerfectClosure K p ≃ₐ[K] _root_.perfectClosure K Kbar := by
  let Kinf := _root_.perfectClosure K Kbar
  have _ : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K Kbar).injective p
  have _ : CharP Kinf p := charP_of_injective_algebraMap (algebraMap K Kinf).injective p
  have _ : PerfectField Kinf := _root_.perfectClosure.perfectField K Kbar
  have _ : PerfectRing Kinf p := inferInstance
  let f₀ : PerfectClosure K p →+* Kinf := PerfectClosure.lift K p Kinf (algebraMap K Kinf)
  have hf₀_alg : ∀ c : K, f₀ (algebraMap K (PerfectClosure K p) c) = algebraMap K Kinf c :=
    fun c ↦ by
      rw [PerfectClosure.algebraMap_eq_of]
      exact congrFun (congrArg DFunLike.coe
        ((PerfectClosure.lift K p Kinf).symm_apply_apply (algebraMap K Kinf))) c
  let f : PerfectClosure K p →ₐ[K] Kinf := { toRingHom := f₀, commutes' := hf₀_alg }
  have hf_surj : Function.Surjective f := fun c ↦ by
    obtain ⟨n, a, ha⟩ := (mem_perfectClosure_iff_pow_mem p).mp c.2
    refine ⟨PerfectClosure.mk K p (n, a), (injective_frobenius Kinf p).iterate n ?_⟩
    change (frobenius Kinf p)^[n] (f.toRingHom (PerfectClosure.mk K p (n, a))) = _
    rw [← f.toRingHom.map_iterate_frobenius _ _ n, PerfectClosure.iterate_frobenius_mk,
      ← PerfectClosure.algebraMap_eq_of, iterate_frobenius]
    change f (algebraMap K (PerfectClosure K p) a) = c ^ p ^ n
    rw [AlgHom.commutes]
    exact Subtype.ext (by simpa [SubmonoidClass.coe_pow] using ha)
  exact AlgEquiv.ofBijective f ⟨f.injective, hf_surj⟩

private theorem geomSingularityDegree_eq_sum_range_of_lt_aux
    {Kbar Fbar Kinf Finf : Type*} [Field Kbar] [Field Fbar] [Field Kinf] [Field Finf]
    [Algebra K Kbar] [Algebra K Fbar] [Algebra F Fbar] [Algebra Kbar Fbar]
    [IsScalarTower K F Fbar] [IsScalarTower K Kbar Fbar]
    [Algebra K Kinf] [Algebra Kinf Kbar] [Algebra Kinf Fbar]
    [IsScalarTower K Kinf Kbar] [IsScalarTower Kinf Kbar Fbar]
    [Algebra K Finf] [Algebra F Finf] [Algebra Kinf Finf] [Algebra Finf Fbar]
    [IsScalarTower K F Finf] [IsScalarTower K Kinf Finf]
    [IsScalarTower F Finf Fbar] [IsScalarTower Kinf Finf Fbar]
    [Algebra.IsAlgebraic K Kbar]
    [IsPurelyInseparable K Kinf] [Algebra.IsSeparable Kinf Kbar]
    [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    (hFbar : constantCompositum F Kbar Fbar = ⊤)
    (hFinf : constantCompositum F Kinf Finf = ⊤)
    (P : Place K F) (hgeom : P.singularityDegree Kbar Fbar = P.geomSingularityDegree)
    (φ : PerfectClosure K p ≃ₐ[K] Kinf) {N : ℕ}
    (hN : P.frobSingularityDegree p < p ^ N) :
    P.geomSingularityDegree =
      ∑ i ∈ Finset.range N, (P.restrictFrob p i).frobSingularityDegree p := by
  have _ : Algebra.IsAlgebraic K Kinf := IsPurelyInseparable.isAlgebraic K Kinf
  have _ : Algebra.IsAlgebraic F Finf := isAlgebraic_of_constantCompositum_eq_top (k := K) hFinf
  have _ : Algebra.IsIntegral F Finf := Algebra.IsAlgebraic.isIntegral
  have hcomp_inf : constantCompositum Finf Kbar Fbar = ⊤ := by
    have hle : constantCompositum F Kbar Fbar ≤
        (constantCompositum Finf Kbar Fbar).restrictScalars F :=
      (constantCompositum_le_iff F Kbar Fbar).mpr fun c ↦
        algebraMap_mem_constantCompositum Finf Kbar Fbar c
    rw [hFbar] at hle
    exact eq_top_iff.mpr fun z _ ↦ hle IntermediateField.mem_top
  have hex_inf : IsIntegrallyClosedIn Kinf Finf :=
    isIntegrallyClosedIn_of_isGeometricallyReduced_constantCompositum_eq_top hex hFinf
  have htw := P.singularityDegree_tower_of_isAlgebraic
    (L := Kinf) (FL := Finf) (k' := Kbar) (F' := Fbar) hF hex hFinf hFbar
  dsimp only at htw
  have hsum_zero : (∑ᶠ Q ∈ {Q : Place Kinf Finf | Q.restrict K F = P},
      Q.singularityDegree Kbar Fbar) = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun Q _ ↦
      Q.singularityDegree_eq_zero_of_isSeparable hex_inf hcomp_inf
  rw [hsum_zero, add_zero, hgeom] at htw
  have h_inv_eq (n : ℕ) :
      let Ln : IntermediateField K Kinf := (invFrobField K p n).map φ.toAlgHom
      let _ : Algebra Ln (constantCompositum F Ln Finf) := constantCompositumAlgebra F Ln Finf
      have _ : IsScalarTower K Ln (constantCompositum F Ln Finf) :=
        isScalarTower_base_constantCompositum K F Ln Finf
      P.singularityDegree Ln (constantCompositum F Ln Finf) =
        ∑ i ∈ Finset.range n, (P.restrictFrob p i).frobSingularityDegree p := by
    intro Ln _ _
    have _ : IsScalarTower Ln (constantCompositum F Ln Finf) Finf :=
      isScalarTower_constantCompositum F Ln Finf
    have hFLn : constantCompositum F Ln (constantCompositum F Ln Finf) = ⊤ :=
      (constantCompositum_eq_top_iff F Ln Finf _).mpr rfl
    let σn : invFrobField K p n ≃ₐ[K] Ln :=
      { toFun := fun x ↦ ⟨φ x.1, x.1, x.2, rfl⟩
        invFun := fun y ↦ ⟨φ.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := y.2
          rwa [show φ.symm y.1 = x by rw [← hxy]; exact φ.symm_apply_apply x]⟩
        left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
        map_mul' := fun _ _ ↦ Subtype.ext (φ.map_mul _ _)
        map_add' := fun _ _ ↦ Subtype.ext (φ.map_add _ _)
        commutes' := fun c ↦ Subtype.ext (φ.commutes c) }
    have _ : Algebra.IsAlgebraic K Ln := Algebra.IsAlgebraic.tower_bot K Ln Kinf
    have _ : Algebra.IsAlgebraic K (invFrobField K p n) := IsPurelyInseparable.isAlgebraic _ _
    rw [← singularityDegree_frobConstantExt p hF hex P n]
    exact (singularityDegree_congr_constant hex
      (constantCompositum_frobConstantExt_eq_top K F p n) hFLn σn P).symm
  have hle_sum (n : ℕ) :
      ∑ i ∈ Finset.range n, (P.restrictFrob p i).frobSingularityDegree p ≤
        P.geomSingularityDegree := by
    let Ln : IntermediateField K Kinf := (invFrobField K p n).map φ.toAlgHom
    let _ : Algebra Ln (constantCompositum F Ln Finf) := constantCompositumAlgebra F Ln Finf
    have _ : IsScalarTower K Ln (constantCompositum F Ln Finf) :=
      isScalarTower_base_constantCompositum K F Ln Finf
    let T : IntermediateField K Kinf := ⊤
    let _ : Algebra T (constantCompositum F T Finf) := constantCompositumAlgebra F T Finf
    have _ : IsScalarTower K T (constantCompositum F T Finf) :=
      isScalarTower_base_constantCompositum K F T Finf
    have _ : IsScalarTower T (constantCompositum F T Finf) Finf :=
      isScalarTower_constantCompositum F T Finf
    have hFtop : constantCompositum F T (constantCompositum F T Finf) = ⊤ :=
      (constantCompositum_eq_top_iff F T Finf _).mpr rfl
    have _ : Algebra.IsAlgebraic K T := Algebra.IsAlgebraic.tower_bot K T Kinf
    have hmono := P.singularityDegree_mono_intermediateField (F' := Finf) hF hex
      (le_top : Ln ≤ T)
    dsimp only at hmono
    have heq_top := singularityDegree_congr_constant hex hFtop hFinf
      (IntermediateField.topEquiv : T ≃ₐ[K] Kinf) P
    rw [← h_inv_eq n]; exact hmono.trans (heq_top.trans htw.symm).le
  obtain ⟨L, hL, hLP⟩ := P.exists_finiteDimensional_singularityDegree_eq hF hex hFinf
  let _ : FiniteDimensional K L := hL
  let b := Module.finBasis K L
  have hpow_ex (i) : ∃ m : ℕ, φ.symm (b i : Kinf) ∈ invFrobField K p m := by
    obtain ⟨⟨k, a⟩, hk⟩ := PerfectClosure.mk_surjective K p (φ.symm (b i : Kinf))
    exact ⟨k, hk ▸ mk_mem_invFrobField K p k a⟩
  choose m hm using hpow_ex
  let M : ℕ := Finset.univ.sup m
  have hL_le : L ≤ (invFrobField K p M).map φ.toAlgHom := fun x hxL ↦ by
    have hx_sum : (⟨x, hxL⟩ : L) = ∑ i, b.repr ⟨x, hxL⟩ i • b i := (b.sum_repr _).symm
    have hx_coe : x = ∑ i, b.repr ⟨x, hxL⟩ i • (b i : Kinf) := by
      have h := congrArg (Subtype.val : L → Kinf) hx_sum
      change x = Subtype.val (∑ i, b.repr ⟨x, hxL⟩ i • b i) at h
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h
    have hphi : φ.symm x ∈ invFrobField K p M := by
      rw [hx_coe, map_sum]
      refine Subfield.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]
      exact (invFrobField K p M).smul_mem
        (invFrobField_mono K p (Finset.le_sup (Finset.mem_univ i)) (hm i))
    exact ⟨φ.symm x, hphi, φ.apply_symm_apply x⟩
  have hgeo_le : P.geomSingularityDegree ≤
      ∑ i ∈ Finset.range M, (P.restrictFrob p i).frobSingularityDegree p := by
    have hmono := P.singularityDegree_mono_intermediateField (F' := Finf) hF hex hL_le
    dsimp only at hmono; rw [hLP, ← htw, h_inv_eq M] at hmono; exact hmono
  have hzero : ∀ i ≥ N, (P.restrictFrob p i).frobSingularityDegree p = 0 := fun i hi ↦
    frobSingularityDegree_restrictFrob_eq_zero_of_lt p hF hex <|
      lt_of_lt_of_le hN (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi)
  have hsum_eq (K' : ℕ) (hNK : N ≤ K') :
      ∑ i ∈ Finset.range K', (P.restrictFrob p i).frobSingularityDegree p =
        ∑ i ∈ Finset.range N, (P.restrictFrob p i).frobSingularityDegree p :=
    (Finset.sum_subset (Finset.range_mono hNK) fun i _ hiN ↦
      hzero i (by simpa [Finset.mem_range, not_lt] using hiN)).symm
  have hle_max : P.geomSingularityDegree ≤
      ∑ i ∈ Finset.range (max N M), (P.restrictFrob p i).frobSingularityDegree p :=
    hgeo_le.trans (Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_right N M)))
  rw [hsum_eq (max N M) (le_max_left N M)] at hle_max
  exact le_antisymm hle_max (hle_sum N)

/-- If `Δ(P) < p ^ N`, then `δ(P) = ∑ i ∈ Finset.range N, Δ(P_i)`. -/
theorem geomSingularityDegree_eq_sum_range_of_lt [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F) (P : Place K F) {N : ℕ}
    (hN : P.frobSingularityDegree p < p ^ N) :
    P.geomSingularityDegree =
      ∑ i ∈ Finset.range N, (P.restrictFrob p i).frobSingularityDegree p := by
  let Kbar := algClosureConst K F
  let Fbar := algClosureExt K F
  let Kinf := _root_.perfectClosure K Kbar
  have _ : IsScalarTower Kinf Kbar Fbar := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K Kinf Fbar := .of_algebraMap_eq fun c ↦ by
    change algebraMap K Fbar c = algebraMap Kbar Fbar (algebraMap Kinf Kbar (algebraMap K Kinf c))
    rw [← IsScalarTower.algebraMap_apply K Kinf Kbar, ← IsScalarTower.algebraMap_apply K Kbar Fbar]
  let Finf := constantCompositum F Kinf Fbar
  let _ : Algebra Kinf Finf := constantCompositumAlgebra F Kinf Fbar
  have _ : IsScalarTower Kinf Finf Fbar := isScalarTower_constantCompositum F Kinf Fbar
  have _ : IsScalarTower K Kinf Finf := isScalarTower_base_constantCompositum K F Kinf Fbar
  have hFinf' : constantCompositum F Kinf Finf = ⊤ :=
    (constantCompositum_eq_top_iff F Kinf Fbar Finf).mpr rfl
  have _ : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K Kbar).injective p
  have _ : PerfectRing Kbar p := PerfectRing.ofSurjective Kbar p fun x ↦
    IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  have _ : PerfectField Kbar := PerfectRing.toPerfectField Kbar p
  have _ : PerfectField Kinf := _root_.perfectClosure.perfectField K Kbar
  have _ : Algebra.IsAlgebraic Kinf Kbar := Algebra.IsAlgebraic.tower_top (K := K) Kinf
  have _ : Algebra.IsSeparable Kinf Kbar := inferInstance
  exact geomSingularityDegree_eq_sum_range_of_lt_aux p hF hex
    (constantCompositum_algClosureExt_eq_top K F) hFinf' P
    (geomSingularityDegree_def P).symm (perfectClosureEquiv p Kbar) hN

/-- **Frobenius tower formula (finsum form)**: `δ(P) = ∑ᶠ n, Δ(P_n)`. -/
theorem geomSingularityDegree_eq_finsum_frobSingularityDegree
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (P : Place K F) :
    P.geomSingularityDegree = ∑ᶠ n : ℕ, (P.restrictFrob p n).frobSingularityDegree p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hN : P.frobSingularityDegree p < p ^ (P.frobSingularityDegree p) := Nat.lt_pow_self hp
  have hsupp : Function.support (fun n : ℕ ↦ (P.restrictFrob p n).frobSingularityDegree p) ⊆
      Finset.range (P.frobSingularityDegree p) := fun n hn ↦ by
    rw [Function.mem_support] at hn
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hn (frobSingularityDegree_restrictFrob_eq_zero_of_lt p hF hex
      (lt_of_lt_of_le hN (Nat.pow_le_pow_right hp.le (not_lt.mp hge))))
  rw [geomSingularityDegree_eq_sum_range_of_lt p hF hex P hN,
    finsum_eq_sum_of_support_subset _ hsupp]

/-- **Frobenius tower formula (`tsum` form)**: `δ(P) = ∑' n, Δ(P_n)`. -/
theorem geomSingularityDegree_eq_tsum_frobSingularityDegree
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (P : Place K F) :
    P.geomSingularityDegree = ∑' n : ℕ, (P.restrictFrob p n).frobSingularityDegree p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hN : P.frobSingularityDegree p < p ^ (P.frobSingularityDegree p) := Nat.lt_pow_self hp
  have hzero : ∀ n ∉ (Finset.range (P.frobSingularityDegree p) : Finset ℕ),
      (P.restrictFrob p n).frobSingularityDegree p = 0 := fun n hn ↦
    frobSingularityDegree_restrictFrob_eq_zero_of_lt p hF hex
      (lt_of_lt_of_le hN (Nat.pow_le_pow_right hp.le (by simpa [Finset.mem_range] using hn)))
  rw [geomSingularityDegree_eq_sum_range_of_lt p hF hex P hN, tsum_eq_sum hzero]

/-- **Tail formula for `P_n`**: `δ(P_n) = ∑ᶠ i, Δ(P_{n + i})`. -/
theorem geomSingularityDegree_restrictFrob_eq_finsum
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (P : Place K F) (n : ℕ) :
    (P.restrictFrob p n).geomSingularityDegree =
      ∑ᶠ i : ℕ, (P.restrictFrob p (n + i)).frobSingularityDegree p := by
  rw [geomSingularityDegree_eq_finsum_frobSingularityDegree p
    (isFunctionField_frobeniusPullback p hF n) (isIntegrallyClosedIn_frobeniusPullback p hex n)]
  exact finsum_congr fun i ↦ frobSingularityDegree_restrictFrob_restrictFrob p hF P n i

/-- **One-step shift identity**: `δ(P) = Δ(P) + δ(P_1)`. -/
theorem geomSingularityDegree_eq_frobSingularityDegree_add
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (P : Place K F) :
    P.geomSingularityDegree =
      P.frobSingularityDegree p + (P.restrictFrob p 1).geomSingularityDegree := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let N := P.frobSingularityDegree p
  have hN : P.frobSingularityDegree p < p ^ N := Nat.lt_pow_self hp
  have hN1 : P.frobSingularityDegree p < p ^ (N + 1) :=
    lt_of_lt_of_le hN (Nat.pow_le_pow_right hp.le (Nat.le_succ N))
  have hN1_sub : (P.restrictFrob p 1).frobSingularityDegree p < p ^ N := by
    have hle := mul_frobSingularityDegree_restrictFrob_one_le p hF hex P
    have : p * (P.restrictFrob p 1).frobSingularityDegree p < p * p ^ N := by
      rw [← pow_succ']; exact lt_of_le_of_lt hle hN1
    exact Nat.lt_of_mul_lt_mul_left this
  rw [geomSingularityDegree_eq_sum_range_of_lt p hF hex P hN1,
    geomSingularityDegree_eq_sum_range_of_lt p (isFunctionField_frobeniusPullback p hF 1)
      (isIntegrallyClosedIn_frobeniusPullback p hex 1) (P.restrictFrob p 1) hN1_sub,
    Finset.sum_range_succ']
  have h0 : (P.restrictFrob p 0).frobSingularityDegree p = P.frobSingularityDegree p := by
    conv_rhs => rw [← map_restrictFrob_zero p P]
    exact (frobSingularityDegree_map p (isFunctionField_frobeniusPullback p hF 0)
      (frobeniusPullbackZeroEquiv p) (P.restrictFrob p 0)).symm
  rw [h0, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobSingularityDegree_restrictFrob_restrictFrob p hF P 1 i, Nat.add_comm 1 i]

/-- **Difference formula**: `Δ(P) = δ(P) - δ(P_1)`. -/
theorem frobSingularityDegree_eq_geomSingularityDegree_sub
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (P : Place K F) :
    P.frobSingularityDegree p =
      P.geomSingularityDegree - (P.restrictFrob p 1).geomSingularityDegree := by
  have h := geomSingularityDegree_eq_frobSingularityDegree_add p hF hex P; omega

/-- A restricted place `P_n` is singular if and only if `Δ(P_n) > 0`. -/
theorem isSingular_restrictFrob_iff [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F) (P : Place K F) (n : ℕ) :
    (P.restrictFrob p n).IsSingular ↔ 0 < (P.restrictFrob p n).frobSingularityDegree p := by
  rw [isSingular_iff]
  constructor
  · intro hpos; by_contra hle
    have h0 : (P.restrictFrob p n).frobSingularityDegree p = 0 := Nat.le_zero.mp (not_lt.mp hle)
    have hlt : (P.restrictFrob p n).frobSingularityDegree p < p ^ 0 := by
      rw [h0, pow_zero]; exact zero_lt_one
    have hdel : (P.restrictFrob p n).geomSingularityDegree = 0 := by
      simpa using geomSingularityDegree_eq_sum_range_of_lt p
        (isFunctionField_frobeniusPullback p hF n) (isIntegrallyClosedIn_frobeniusPullback p hex n)
        (P.restrictFrob p n) hlt
    omega
  · intro hpos
    have hadd := geomSingularityDegree_eq_frobSingularityDegree_add p
      (isFunctionField_frobeniusPullback p hF n) (isIntegrallyClosedIn_frobeniusPullback p hex n)
      (P.restrictFrob p n)
    omega

/-- If `Δ(P) < p ^ n`, then `P_n` is non-singular. -/
theorem not_isSingular_restrictFrob_of_lt [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F) {P : Place K F} {n : ℕ}
    (h : P.frobSingularityDegree p < p ^ n) :
    ¬ (P.restrictFrob p n).IsSingular := by
  rw [isSingular_restrictFrob_iff p hF hex P n,
    frobSingularityDegree_restrictFrob_eq_zero_of_lt p hF hex h]; omega

private theorem pow_mul_frobSingularityDegree_restrictFrob_le
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (P : Place K F) (n : ℕ) :
    p ^ n * (P.restrictFrob p n).frobSingularityDegree p ≤ P.frobSingularityDegree p := by
  induction n generalizing F P with
  | zero =>
    rw [pow_zero, one_mul]
    conv_rhs => rw [← map_restrictFrob_zero p P]
    rw [frobSingularityDegree_map p (isFunctionField_frobeniusPullback p hF 0)
      (frobeniusPullbackZeroEquiv p) (P.restrictFrob p 0)]
  | succ n ih =>
    have hih := ih (isFunctionField_frobeniusPullback p hF 1)
      (isIntegrallyClosedIn_frobeniusPullback p hex 1) (P.restrictFrob p 1)
    have hstep0 := mul_frobSingularityDegree_restrictFrob_one_le p hF hex P
    rw [frobSingularityDegree_restrictFrob_restrictFrob p hF P 1 n, Nat.add_comm 1 n] at hih
    calc p ^ (n + 1) * (P.restrictFrob p (n + 1)).frobSingularityDegree p
        = p * (p ^ n * (P.restrictFrob p (n + 1)).frobSingularityDegree p) := by ring
      _ ≤ p * (P.restrictFrob p 1).frobSingularityDegree p := Nat.mul_le_mul_left p hih
      _ ≤ P.frobSingularityDegree p := hstep0

/-- If `2 * Δ(P) < (p - 1) * p ^ n`, then `P_n` is non-singular. -/
theorem not_isSingular_restrictFrob_of_two_mul_lt [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F) {P : Place K F} {n : ℕ}
    (h : 2 * P.frobSingularityDegree p < (p - 1) * p ^ n) :
    ¬ (P.restrictFrob p n).IsSingular := by
  intro hsing
  have hpos := (isSingular_restrictFrob_iff p hF hex P n).mp hsing
  have hFn := isFunctionField_frobeniusPullback p hF n
  have hexn := isIntegrallyClosedIn_frobeniusPullback p hex n
  have hdvd := mul_degree_restrictFrob_one_dvd_two_mul_frobSingularityDegree p hFn hexn
    (P.restrictFrob p n)
  have hdeg_pos : 1 ≤ ((P.restrictFrob p n).restrictFrob p 1).degree :=
    ((P.restrictFrob p n).restrictFrob p 1).one_le_degree_of_isFunctionField
      (isFunctionField_frobeniusPullback p hFn 1)
  have hp1 : 1 ≤ p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hle_two : (p - 1) ≤ 2 * (P.restrictFrob p n).frobSingularityDegree p :=
    le_trans (Nat.le_mul_of_pos_right (p - 1) hdeg_pos) (Nat.le_of_dvd (by omega) hdvd)
  have hpow_le := pow_mul_frobSingularityDegree_restrictFrob_le p hF hex P n
  have hmul_le : (p - 1) * p ^ n ≤ 2 * P.frobSingularityDegree p := by
    calc (p - 1) * p ^ n
        ≤ 2 * (P.restrictFrob p n).frobSingularityDegree p * p ^ n := Nat.mul_le_mul_right _ hle_two
      _ = 2 * (p ^ n * (P.restrictFrob p n).frobSingularityDegree p) := by ring
      _ ≤ 2 * P.frobSingularityDegree p := Nat.mul_le_mul_left 2 hpow_le
  omega

/-- Divisibility of `2 * δ(P)` by `p - 1`: in characteristic `p > 2`, `(p - 1) / 2 ∣ δ(P)`. -/
theorem mul_pred_dvd_two_mul_geomSingularityDegree [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F) (P : Place K F) :
    (p - 1) ∣ 2 * P.geomSingularityDegree := by
  have hN : P.frobSingularityDegree p < p ^ (P.frobSingularityDegree p) :=
    Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  rw [geomSingularityDegree_eq_sum_range_of_lt p hF hex P hN, Finset.mul_sum]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have hdvd := mul_degree_restrictFrob_one_dvd_two_mul_frobSingularityDegree p
    (isFunctionField_frobeniusPullback p hF i) (isIntegrallyClosedIn_frobeniusPullback p hex i)
    (P.restrictFrob p i)
  exact dvd_trans (dvd_mul_right (p - 1) _) hdvd

end TowerSeries

/-! ### 2. Separability criteria and Fanelli–Schröer / Stichtenoth characterization -/

section SeparabilityCriteria

/-- **Purely inseparable constant-extension vanishing at separable places** (characteristic-free):
if `k' / k` is purely inseparable (finite or infinite) and `P` is a separable place of `F / k`,
then `P.singularityDegree k' F' = 0`. No `IsIntegrallyClosedIn` hypothesis is needed. -/
theorem singularityDegree_eq_zero_of_isSeparable_of_isPurelyInseparable
    {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'] [IsPurelyInseparable k k']
    (hF : IsFunctionField k F) (h : constantCompositum F k' F' = ⊤) (P : Place k F)
    (hsep : P.IsSeparable) : P.singularityDegree k' F' = 0 := by
  classical
  have _ : Algebra.IsAlgebraic k k' := IsPurelyInseparable.isAlgebraic k k'
  have _ : Algebra.IsIntegral k k' := Algebra.IsAlgebraic.isIntegral
  have _ : Algebra.IsIntegral F F' :=
    (isAlgebraic_of_constantCompositum_eq_top (k := k) h).isIntegral
  have heq : P.constantSpanIntegers k' F' = P.integralClosureSubmodule k' F' := by
    refine le_antisymm (P.constantSpanIntegers_le_integralClosureSubmodule k' F') fun z hz ↦ ?_
    obtain ⟨L, hL, hzL⟩ := exists_finiteDimensional_constantSubfield_of_mem_constantCompositum
      (k := k) (F := F) (by rw [h]; exact IntermediateField.mem_top (x := z))
    let _ : FiniteDimensional k L := hL
    have _ : IsPurelyInseparable k L := IsPurelyInseparable.tower_bot k L k'
    let FL := constantCompositum F L F'
    let _ : Algebra L FL := constantCompositumAlgebra F L F'
    have _ : IsScalarTower L FL F' := isScalarTower_constantCompositum F L F'
    have _ : IsScalarTower k L FL := isScalarTower_base_constantCompositum k F L F'
    have hFL : constantCompositum F L FL = ⊤ := (constantCompositum_eq_top_iff F L F' FL).mpr rfl
    have hFL_ff : IsFunctionField L FL := hF.of_constantCompositum_eq_top hFL
    have _ : Algebra.IsAlgebraic F FL := isAlgebraic_of_constantCompositum_eq_top (k := k) hFL
    have _ : Algebra.IsIntegral F FL := Algebra.IsAlgebraic.isIntegral
    obtain ⟨Q, hQP⟩ := restrict_surjective (k := k) (F := F) hFL_ff P
    dsimp only at hQP
    have hsepQ : Algebra.IsSeparable k (Q.restrict k F).ResidueField := by
      rw [hQP]; exact (P.isSeparable_iff).mp hsep
    have hn : Module.finrank F FL = Module.finrank k L :=
      TauCeti.finrank_eq_finrank_of_isPurelyInseparable_of_isSeparable_residueField hF hFL Q
    have he : ramificationIdx F Q = 1 := ramificationIdx_eq_one_of_isPurelyInseparable hF hFL Q
    have hz_intL : IsIntegral P.integers (⟨z, hzL⟩ : FL) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom P.integers FL F')
        (algebraMap FL F').injective).mp ((Place.mem_integralClosureSubmodule_iff k' F' P).mp hz)
    have hzQ : (⟨z, hzL⟩ : FL) ∈ Q.integers :=
      (Place.mem_integralClosureSubmodule_iff_forall_restrict_eq L FL P hFL_ff).mp
        ((Place.mem_integralClosureSubmodule_iff L FL P).mpr hz_intL) Q hQP
    let b := Module.finBasis k L
    let B := constantBasisOfFinrankEq hFL hn b
    have hcoord : ∀ j, B.repr ⟨z, hzL⟩ j ∈ P.integers := by
      by_contra hnot
      push Not at hnot
      let S : Finset (Fin (Module.finrank k L)) := Finset.univ.filter fun j ↦ B.repr ⟨z, hzL⟩ j ≠ 0
      have hS : S.Nonempty := by
        obtain ⟨j₀, hj₀⟩ := hnot
        exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h0 ↦ hj₀ (h0.symm ▸ P.integers.zero_mem)⟩⟩
      obtain ⟨j₀, hj₀S, hj₀_min⟩ :=
        Finset.exists_min_image S (fun j ↦ P.ord (B.repr ⟨z, hzL⟩ j)) hS
      have hc₀_ne : B.repr ⟨z, hzL⟩ j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
      have hc₀_not : B.repr ⟨z, hzL⟩ j₀ ∉ P.integers := by
        intro hc₀
        have hc₀_nn : 0 ≤ P.ord (B.repr ⟨z, hzL⟩ j₀) := (P.mem_integers_iff_ord_nonneg).mp hc₀
        obtain ⟨j₁, hj₁⟩ := hnot
        have hj₁_ne : B.repr ⟨z, hzL⟩ j₁ ≠ 0 := fun h0 ↦ hj₁ (h0.symm ▸ P.integers.zero_mem)
        exact hj₁ ((P.mem_integers_iff_ord_nonneg).mpr
          (hc₀_nn.trans (hj₀_min j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_ne⟩))))
      have hc₀_neg : P.ord (B.repr ⟨z, hzL⟩ j₀) < 0 := by
        rwa [← not_le, ← P.mem_integers_iff_ord_nonneg]
      let s : F := (B.repr ⟨z, hzL⟩ j₀)⁻¹
      have hs_ne : s ≠ 0 := inv_ne_zero hc₀_ne
      have hs_pos : 0 < P.ord s := by
        change 0 < P.ord (B.repr ⟨z, hzL⟩ j₀)⁻¹; rw [P.ord_inv]; omega
      have hsc_mem : ∀ j, s * B.repr ⟨z, hzL⟩ j ∈ P.integers := fun j ↦ by
        by_cases hj : B.repr ⟨z, hzL⟩ j = 0
        · rw [hj, mul_zero]; exact P.integers.zero_mem
        · refine (P.mem_integers_iff_ord_nonneg).mpr ?_
          rw [P.ord_mul hs_ne hj, P.ord_inv]
          have := hj₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩); omega
      have hsz_sum : algebraMap F FL s * (⟨z, hzL⟩ : FL) =
          ∑ j, algebraMap F FL (s * B.repr ⟨z, hzL⟩ j) * algebraMap L FL (b j) := by
        conv_lhs => rw [← B.sum_repr ⟨z, hzL⟩]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, constantBasisOfFinrankEq_apply hFL hn b j, ← mul_assoc, ← map_mul]
      have hsz_Q : algebraMap F FL s * (⟨z, hzL⟩ : FL) ∈ Q.integers :=
        mul_mem ((Place.mem_integers_restrict_iff k F Q s).mp
          (hQP ▸ (P.mem_integers_iff_ord_nonneg).mpr hs_pos.le)) hzQ
      have hsz_res : IsLocalRing.residue Q.integers
          ⟨algebraMap F FL s * (⟨z, hzL⟩ : FL), hsz_Q⟩ = 0 := by
        by_cases h0 : algebraMap F FL s * (⟨z, hzL⟩ : FL) = 0
        · rw [show (⟨algebraMap F FL s * (⟨z, hzL⟩ : FL), hsz_Q⟩ : Q.integers) = 0 from
            Subtype.ext h0, map_zero]
        · refine (Q.residue_eq_zero_iff_ord_pos h0).mpr ?_
          rw [Q.ord_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),
            Q.ord_algebraMap_restrict k F, hQP, he, Nat.cast_one, one_mul]
          have hz_nn : 0 ≤ Q.ord ⟨z, hzL⟩ := (Q.mem_integers_iff_ord_nonneg).mp hzQ
          omega
      let _ := Place.integersAlgebraBase k Q
      have _ := Place.isScalarTower_integersAlgebraBase k Q
      have _ := Place.isScalarTower_integers_restrict k F Q
      have hterm_mem (j : Fin (Module.finrank k L)) :
          algebraMap F FL (s * B.repr ⟨z, hzL⟩ j) * algebraMap L FL (b j) ∈ Q.integers :=
        mul_mem ((Place.mem_integers_restrict_iff k F Q _).mp (hQP ▸ hsc_mem j))
          (Q.algebraMap_mem_integers (b j))
      have hsum_res : ∑ j, algebraMap (Q.restrict k F).ResidueField Q.ResidueField
          (IsLocalRing.residue (Q.restrict k F).integers ⟨s * B.repr ⟨z, hzL⟩ j,
            hQP ▸ hsc_mem j⟩) * algebraMap L Q.ResidueField (b j) = 0 := by
        have hlift : (⟨algebraMap F FL s * (⟨z, hzL⟩ : FL), hsz_Q⟩ : Q.integers) =
            ∑ j, ⟨algebraMap F FL (s * B.repr ⟨z, hzL⟩ j) * algebraMap L FL (b j), hterm_mem j⟩ :=
          Subtype.ext (by simp only [AddSubmonoidClass.coe_finsetSum]; exact hsz_sum)
        rw [hlift, map_sum] at hsz_res
        refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hsz_res
        have hm := congrArg (IsLocalRing.residue Q.integers)
          (show (⟨algebraMap F FL (s * B.repr ⟨z, hzL⟩ j) * algebraMap L FL (b j),
              hterm_mem j⟩ : Q.integers) =
            algebraMap (Q.restrict k F).integers Q.integers
              ⟨s * B.repr ⟨z, hzL⟩ j, hQP ▸ hsc_mem j⟩ *
              algebraMap L Q.integers (b j) from Subtype.ext rfl)
        rw [hm, map_mul, ← IsLocalRing.ResidueField.algebraMap_residue,
          ← Q.algebraMap_residueField (R := L)]
      let S_res : IntermediateField k Q.ResidueField :=
        (IsScalarTower.toAlgHom k (Q.restrict k F).ResidueField Q.ResidueField).fieldRange
      have _ : Algebra.IsSeparable k S_res :=
        AlgEquiv.Algebra.isSeparable
          (IsScalarTower.toAlgHom k (Q.restrict k F).ResidueField Q.ResidueField).equivFieldRange
      have hld : S_res.LinearDisjoint L :=
        S_res.linearDisjoint_of_isPurelyInseparable_of_isSeparable L
      have hli_S : LinearIndependent S_res (fun j ↦ algebraMap L Q.ResidueField (b j)) := by
        simpa only [Function.comp_def] using hld.linearIndependent_right' b.linearIndependent
      let u : Fin (Module.finrank k L) → S_res := fun j ↦
        ⟨algebraMap (Q.restrict k F).ResidueField Q.ResidueField
          (IsLocalRing.residue (Q.restrict k F).integers ⟨s * B.repr ⟨z, hzL⟩ j, hQP ▸ hsc_mem j⟩),
          _, rfl⟩
      have hlin0 : ∑ j, u j • algebraMap L Q.ResidueField (b j) = 0 := by convert hsum_res using 2
      have hu0 := linearIndependent_iff'.mp hli_S Finset.univ u hlin0 j₀ (Finset.mem_univ j₀)
      have hj₀_res : (⟨s * B.repr ⟨z, hzL⟩ j₀, hQP ▸ hsc_mem j₀⟩ :
          (Q.restrict k F).integers) = 1 := Subtype.ext (inv_mul_cancel₀ hc₀_ne)
      exact one_ne_zero
        (by simpa [u, hj₀_res] using congrArg Subtype.val hu0 : (1 : Q.ResidueField) = 0)
    have hz_spanL : (⟨z, hzL⟩ : FL) ∈ P.constantSpanIntegers L FL :=
      (Place.mem_constantSpanIntegers_iff hFL hn b P).mpr hcoord
    have hle : Submodule.map (IsScalarTower.toAlgHom L FL F').toLinearMap
        (P.constantSpanIntegers L FL) ≤ (P.constantSpanIntegers k' F').restrictScalars L := by
      rw [Submodule.map_le_iff_le_comap, Place.constantSpanIntegers_le_iff]
      exact fun f hf ↦ Place.algebraMap_mem_constantSpanIntegers k' F' hf
    exact hle ⟨⟨z, hzL⟩, hz_spanL, rfl⟩
  have hsub : Subsingleton (P.singularityQuotient k' F') :=
    Submodule.Quotient.subsingleton_iff.mpr (Submodule.submoduleOf_eq_top.mpr heq.ge)
  rw [Place.singularityDegree_def]
  exact Module.finrank_zero_of_subsingleton

/-- Every separable place `P` has vanishing `K^{1/p}`-singularity degree: `Δ(P) = 0`. -/
theorem frobSingularityDegree_eq_zero_of_isSeparable {K F : Type*} [Field K] [Field F]
    [Algebra K F] (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]
    (hF : IsFunctionField K F) (P : Place K F) (hsep : P.IsSeparable) :
    P.frobSingularityDegree p = 0 :=
  singularityDegree_eq_zero_of_isSeparable_of_isPurelyInseparable hF
    (constantCompositum_frobConstantExt_eq_top K F p 1) P hsep

/-- Every separable place `P` is non-singular: `δ(P) = 0` (characteristic-free). -/
theorem geomSingularityDegree_eq_zero_of_isSeparable {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (P : Place K F) (hsep : P.IsSeparable) :
    P.geomSingularityDegree = 0 := by
  obtain ⟨q, hq⟩ := ExpChar.exists K
  rcases hq with _ | hprime
  · have _ : IsAlgClosure K (algClosureConst K F) := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
    have _ : Algebra.IsSeparable K (algClosureConst K F) := inferInstance
    rw [geomSingularityDegree_def]
    exact P.singularityDegree_eq_zero_of_isSeparable hex
      (constantCompositum_algClosureExt_eq_top K F)
  · have _ : Fact q.Prime := ⟨hprime⟩
    have _ : CharP F q := charP_of_injective_algebraMap (algebraMap K F).injective q
    rw [geomSingularityDegree_eq_finsum_frobSingularityDegree q hF hex P]
    refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
    have _ : IsScalarTower K (P.restrictFrob q n).integers P.integers :=
      .of_algebraMap_eq fun _ ↦ Subtype.ext rfl
    have _ : IsScalarTower K (P.restrictFrob q n).ResidueField P.ResidueField :=
      .of_algebraMap_eq fun c ↦ by
        rw [algebraMap_residueField (R := K), algebraMap_residueField (R := K),
          IsLocalRing.ResidueField.algebraMap_residue]; rfl
    have _ : Algebra.IsSeparable K P.ResidueField := (P.isSeparable_iff).mp hsep
    have hsep_n : (P.restrictFrob q n).IsSeparable :=
      ((P.restrictFrob q n).isSeparable_iff).mpr
        (Algebra.isSeparable_tower_bot_of_isSeparable K (P.restrictFrob q n).ResidueField
          P.ResidueField)
    exact frobSingularityDegree_eq_zero_of_isSeparable q
      (isFunctionField_frobeniusPullback q hF n) (P.restrictFrob q n) hsep_n

/-- **Fanelli–Schröer / Stichtenoth separability criterion** (sufficiency): if `Δ(P) = 0` and
`deg(P) = deg(P_1)`, then `P` is separable. -/
theorem isSeparable_of_frobSingularityDegree_eq_zero_of_degree_eq {K F : Type*} [Field K]
    [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) {P : Place K F} (hΔ : P.frobSingularityDegree p = 0)
    (hdeg : P.degree = (P.restrictFrob p 1).degree) : P.IsSeparable := by
  let F₁ := frobeniusPullback K F p 1
  let P₁ := P.restrictFrob p 1
  have _ := finiteDimensional_quotient_frobeniusSpanIntegers p hF hex P
  have hfin0 : Module.finrank K
      (↥(P₁.filtration 0) ⧸ (P.frobeniusSpanIntegers p).submoduleOf (P₁.filtration 0)) = 0 := by
    rw [← frobSingularityDegree_eq_finrank p hF P]; exact hΔ
  have hle_span : P₁.filtration 0 ≤ P.frobeniusSpanIntegers p :=
    Submodule.submoduleOf_eq_top.mp
      (Submodule.Quotient.subsingleton_iff.mp (Module.finrank_zero_iff.mp hfin0))
  have _ : FiniteDimensional K P.ResidueField := P.finiteDimensional_residueField hF
  have _ : FiniteDimensional K P₁.ResidueField :=
    P₁.finiteDimensional_residueField (isFunctionField_frobeniusPullback p hF 1)
  have _ : IsScalarTower K P₁.integers P.integers := .of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have _ : IsScalarTower K P₁.ResidueField P.ResidueField :=
    .of_algebraMap_eq fun c ↦ by
      rw [algebraMap_residueField (R := K), algebraMap_residueField (R := K),
        IsLocalRing.ResidueField.algebraMap_residue]; rfl
  let ι : P₁.ResidueField →ₗ[K] P.ResidueField :=
    (IsScalarTower.toAlgHom K P₁.ResidueField P.ResidueField).toLinearMap
  have hfr_eq : Module.finrank K P₁.ResidueField = Module.finrank K P.ResidueField := by
    rw [← degree_eq_finrank, ← degree_eq_finrank, hdeg]
  have hι_surj : Function.Surjective ι :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_eq).mp
      (IsScalarTower.toAlgHom K P₁.ResidueField P.ResidueField).injective
  let PowSpan : ℕ → Submodule K P.ResidueField := fun n ↦
    Submodule.span K (Set.range fun b : P.ResidueField ↦ b ^ p ^ n)
  have hspan_one : PowSpan 1 = ⊤ := by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    obtain ⟨ξ, rfl⟩ := hι_surj y
    obtain ⟨⟨x, hx₁⟩, rfl⟩ := IsLocalRing.residue_surjective ξ
    have hx_mem : x ∈ P.frobeniusSpanIntegers p := hle_span ((P₁.mem_filtration_zero_iff).mpr hx₁)
    have hpred : ∀ u : F₁, u ∈ P.frobeniusSpanIntegers p →
        ∃ hu : (u : F) ∈ P.integers, IsLocalRing.residue P.integers ⟨(u : F), hu⟩ ∈ PowSpan 1 := by
      intro u hu; rw [frobeniusSpanIntegers_def] at hu
      induction hu using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨z, hz, hvz⟩ := hv
        refine ⟨hvz ▸ P.integers.pow_mem hz p, Submodule.subset_span ⟨IsLocalRing.residue P.integers
          ⟨z, hz⟩, by dsimp only; rw [pow_one, ← map_pow]; congr 1; exact Subtype.ext hvz.symm⟩⟩
      | zero =>
        exact ⟨P.integers.zero_mem, by
          rw [show (⟨((0 : F₁) : F), P.integers.zero_mem⟩ : P.integers) = 0 from Subtype.ext rfl,
            map_zero]; exact Submodule.zero_mem _⟩
      | add a b _ _ ha hb =>
        obtain ⟨ha₁, ha₂⟩ := ha; obtain ⟨hb₁, hb₂⟩ := hb
        refine ⟨add_mem ha₁ hb₁, ?_⟩
        rw [show (⟨((a + b : F₁) : F), add_mem ha₁ hb₁⟩ : P.integers) =
          ⟨(a : F), ha₁⟩ + ⟨(b : F), hb₁⟩ from Subtype.ext rfl, map_add]
        exact Submodule.add_mem _ ha₂ hb₂
      | smul c a _ ha =>
        obtain ⟨ha₁, ha₂⟩ := ha
        have hca : ((c • a : F₁) : F) ∈ P.integers := by
          rw [Algebra.smul_def, MulMemClass.coe_mul]
          exact mul_mem (P.algebraMap_mem_integers c) ha₁
        refine ⟨hca, ?_⟩
        rw [show (⟨((c • a : F₁) : F), hca⟩ : P.integers) = algebraMap K P.integers c *
            ⟨(a : F), ha₁⟩ from Subtype.ext (by
          change ((c • a : F₁) : F) = algebraMap K F c * (a : F)
          rw [Algebra.smul_def, MulMemClass.coe_mul]; rfl),
          map_mul, ← IsLocalRing.ResidueField.algebraMap_eq, ← Algebra.smul_def]
        exact Submodule.smul_mem _ c ha₂
    obtain ⟨hxF, hxspan⟩ := hpred x hx_mem
    have heq_res : ι (IsLocalRing.residue P₁.integers ⟨x, hx₁⟩) =
        IsLocalRing.residue P.integers ⟨(x : F), hxF⟩ := by
      change IsLocalRing.ResidueField.map (algebraMap P₁.integers P.integers)
        (IsLocalRing.residue P₁.integers ⟨x, hx₁⟩) = _
      rw [IsLocalRing.ResidueField.map_residue]; rfl
    rwa [heq_res]
  have hspan_pow : ∀ n : ℕ, 1 ≤ n → PowSpan n = ⊤ := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hn with h1 | hgt
      · obtain rfl : n = 0 := by omega
        exact hspan_one
      · have ih' := ih (by omega)
        have hstep (z : P.ResidueField) (hz : z ∈ PowSpan n) : z ^ p ∈ PowSpan (n + 1) := by
          have _ : CharP P.ResidueField p :=
            charP_of_injective_algebraMap (algebraMap K P.ResidueField).injective p
          dsimp only [PowSpan] at hz
          induction hz using Submodule.span_induction with
          | mem _ hv =>
            obtain ⟨a, rfl⟩ := hv
            exact Submodule.subset_span ⟨a, by dsimp only; rw [← pow_mul, ← pow_succ]⟩
          | zero => rw [zero_pow (Fact.out : p.Prime).ne_zero]; exact Submodule.zero_mem _
          | add _ _ _ _ hu hv => rw [add_pow_char]; exact Submodule.add_mem _ hu hv
          | smul c _ _ hv =>
            rw [Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def]
            exact Submodule.smul_mem _ (c ^ p) hv
        refine eq_top_iff.mpr fun y hy_top ↦ ?_
        clear hy_top
        have hy1 : y ∈ PowSpan 1 := hspan_one ▸ Submodule.mem_top
        dsimp only [PowSpan] at hy1
        induction hy1 using Submodule.span_induction with
        | mem _ hu =>
          obtain ⟨b, rfl⟩ := hu; dsimp only; rw [pow_one]; exact hstep b (ih' ▸ Submodule.mem_top)
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ hu hv => exact Submodule.add_mem _ hu hv
        | smul c _ _ hu => exact Submodule.smul_mem _ c hu
  let S := separableClosure K P.ResidueField
  have _ : Algebra.IsAlgebraic K P.ResidueField := Algebra.IsAlgebraic.of_finite K P.ResidueField
  have _ : IsPurelyInseparable S P.ResidueField :=
    separableClosure.isPurelyInseparable K P.ResidueField
  have _ : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  have _ : CharP P.ResidueField p :=
    charP_of_injective_algebraMap (algebraMap K P.ResidueField).injective p
  have _ : ExpChar S p := inferInstance
  let e := Module.finBasis K P.ResidueField
  have hpow_ex (i) : ∃ m : ℕ, e i ^ p ^ m ∈ S := by
    obtain ⟨m, s, hs⟩ := (isPurelyInseparable_iff_pow_mem S p).mp inferInstance (e i)
    exact ⟨m, hs ▸ s.2⟩
  choose m hm using hpow_ex
  let N : ℕ := max 1 (Finset.univ.sup m)
  have hall_mem : ∀ r : P.ResidueField, r ^ p ^ N ∈ S := fun r ↦ by
    have hfin (k : ℕ) (f : Fin (Module.finrank K P.ResidueField) → P.ResidueField) :
        (∑ i, f i) ^ p ^ k = ∑ i, f i ^ p ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_mul, ih]
        have hs : ∀ (s : Finset (Fin (Module.finrank K P.ResidueField))) (g : _ → P.ResidueField),
            (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, g i ^ p := fun s g ↦ by
          induction s using Finset.induction_on with
          | empty => simp [(Fact.out : p.Prime).ne_zero]
          | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ihs]
        rw [hs]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul]
    have hr : r = ∑ i, e.repr r i • e i := (e.sum_repr r).symm
    have hsum : r ^ p ^ N = ∑ i, (e.repr r i • e i) ^ p ^ N := by
      conv_lhs => rw [hr]
      exact hfin N _
    rw [hsum]
    refine S.sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def, mul_pow, ← map_pow]
    refine S.mul_mem (S.algebraMap_mem _) ?_
    have hN_ge : m i ≤ N := le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right 1 _)
    rw [show e i ^ p ^ N = (e i ^ p ^ m i) ^ p ^ (N - m i) by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hN_ge]]
    exact _root_.pow_mem (hm i) (p ^ (N - m i))
  have hS_top : S = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    have hy : y ∈ PowSpan N := (hspan_pow N (le_max_left 1 _)) ▸ Submodule.mem_top
    dsimp only [PowSpan] at hy
    have hle_sub : PowSpan N ≤ Subalgebra.toSubmodule S.toSubalgebra := by
      dsimp only [PowSpan]
      exact Submodule.span_le.mpr fun _ ⟨r, hr⟩ ↦ hr ▸ hall_mem r
    exact hle_sub hy
  rw [P.isSeparable_iff]
  exact ⟨fun r ↦ by
    have hr : r ∈ S := hS_top ▸ IntermediateField.mem_top
    exact (mem_separableClosure_iff).mp hr⟩

/-- **Fanelli–Schröer / Stichtenoth separability criterion** (`Δ(P)` form):
`P.IsSeparable ↔ P.frobSingularityDegree p = 0 ∧ P.degree = (P.restrictFrob p 1).degree`. -/
theorem isSeparable_iff_frobSingularityDegree_eq_zero_and_degree_eq {K F : Type*} [Field K]
    [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (P : Place K F) :
    P.IsSeparable ↔
      P.frobSingularityDegree p = 0 ∧ P.degree = (P.restrictFrob p 1).degree := by
  refine ⟨fun hsep ↦ ⟨frobSingularityDegree_eq_zero_of_isSeparable p hF P hsep, ?_⟩,
    fun ⟨hΔ, hdeg⟩ ↦ isSeparable_of_frobSingularityDegree_eq_zero_of_degree_eq p hF hex hΔ hdeg⟩
  let P₁ := P.restrictFrob p 1
  have _ := P.finiteDimensional_residueField hF
  have _ := P₁.finiteDimensional_residueField (isFunctionField_frobeniusPullback p hF 1)
  have _ : IsScalarTower K P₁.integers P.integers := .of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have _ : IsScalarTower K P₁.ResidueField P.ResidueField :=
    .of_algebraMap_eq fun c ↦ by
      rw [algebraMap_residueField (R := K), algebraMap_residueField (R := K),
        IsLocalRing.ResidueField.algebraMap_residue]; rfl
  have _ : Algebra.IsSeparable K P.ResidueField := (P.isSeparable_iff).mp hsep
  have _ : Algebra.IsSeparable K P₁.ResidueField :=
    Algebra.isSeparable_tower_bot_of_isSeparable K P₁.ResidueField P.ResidueField
  rw [P.degree_eq_finrank, P₁.degree_eq_finrank,
    ← Field.finSepDegree_eq_finrank_of_isSeparable K P.ResidueField,
    ← Field.finSepDegree_eq_finrank_of_isSeparable K P₁.ResidueField]
  exact (finSepDegree_residueField_restrictFrob p P 1).symm

/-- **Fanelli–Schröer / Stichtenoth separability criterion** (`δ(P)` form):
`P.IsSeparable ↔ P.geomSingularityDegree = 0 ∧ P.degree = (P.restrictFrob p 1).degree`. -/
theorem isSeparable_iff_geomSingularityDegree_eq_zero_and_degree_eq {K F : Type*} [Field K]
    [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (P : Place K F) :
    P.IsSeparable ↔
      P.geomSingularityDegree = 0 ∧ P.degree = (P.restrictFrob p 1).degree := by
  refine ⟨fun hsep ↦ ⟨geomSingularityDegree_eq_zero_of_isSeparable hF hex P hsep,
    ((isSeparable_iff_frobSingularityDegree_eq_zero_and_degree_eq p hF hex P).mp hsep).2⟩,
    fun ⟨hδ, hdeg⟩ ↦ ?_⟩
  have hadd := geomSingularityDegree_eq_frobSingularityDegree_add p hF hex P
  exact isSeparable_of_frobSingularityDegree_eq_zero_of_degree_eq p hF hex (by omega) hdeg

end SeparabilityCriteria

end TauCeti.Place
