module

public import PaperLib.RepresentationTheory.Modular.PadicJordan
public import TauCeti.Data.Nat.Prime.Basic

/-!
# Prime-to-$p$ Profinite Torus Instances and Matrix Conjugacy Class Equivalence

This module establishes prime-to-$p$ profinite torus instances and the Frobenius-compatible
comparison between $\mathrm{GL}_r(k)$-conjugacy classes of continuous matrix representations and
$r$-dimensional isomorphism classes of continuous discrete representations, grounded under standard
Lean axioms:

1. **Prime-to-$p$ profinite torus instantiation**:
   nontriviality, prime-to-$p$ open quotients (`HasPrimeToPOpenQuotients`), and bounded-exponent
   continuous character finiteness (`HasFiniteBoundedExpContChars`) for
   $\widehat{\mathbb{Z}}^{(p)} = \prod_{\ell \ne p} \mathbb{Z}_\ell$ and
   $\widehat{\mathbb{Z}}^{(p), 2}$.
2. **Matrix conjugacy class equivalence**:
   the basis-attached continuous matrix representation `Rep.matrixRepOfBasis`, its coordinate
   action `Rep.toLin_matrixRepOfBasis_apply`, the canonical bijection
   `Rep.contMatrixRepIsoClassEquiv` between `ContMatrixRepIsoClass k G r` and $r$-dimensional
   classes in `FinDimContDiscreteIsoClass k G`, its evaluation formula
   `Rep.contMatrixRepIsoClassEquiv_mk`, and its compatibility with $p^e$-Frobenius twists
   (`Rep.contMatrixRepIsoClassEquiv_frobTwist`).

## Main declarations

- `TopologicalGroup.PrimeToPPadicProduct`, `TopologicalGroup.PrimeToPPadicTorus`,
  `TopologicalGroup.nontrivial_primeToPPadicProduct`,
  `TopologicalGroup.nontrivial_primeToPPadicTorus`,
  `TopologicalGroup.hasPrimeToPOpenQuotients_primeToPPadicProduct`,
  `TopologicalGroup.hasPrimeToPOpenQuotients_primeToPPadicTorus`,
  `TopologicalGroup.hasFiniteBoundedExpContChars_primeToPPadicProduct`,
  `TopologicalGroup.hasFiniteBoundedExpContChars_primeToPPadicTorus`.
- `Rep.matrixRepOfBasis`, `Rep.toLin_matrixRepOfBasis_apply`,
  `Rep.contMatrixRepIsoClassEquiv`, `Rep.contMatrixRepIsoClassEquiv_mk`,
  `Rep.contMatrixRepIsoClassEquiv_frobTwist`.
-/

@[expose] public section

namespace TopologicalGroup

section PrimeToPPadicInstances

universe v

/-- Prime-to-$p$ profinite product $\widehat{\mathbb{Z}}^{(p)} =
\prod_{\ell \ne p} \mathbb{Z}_\ell$. -/
abbrev PrimeToPPadicProduct (p : ℕ) : Type :=
  ∀ ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ p}, Multiplicative ℤ_[(ℓ : ℕ)]

/-- Rank-$2$ prime-to-$p$ profinite torus $\widehat{\mathbb{Z}}^{(p), 2}$. -/
abbrev PrimeToPPadicTorus (p : ℕ) : Type :=
  PrimeToPPadicProduct p × PrimeToPPadicProduct p

/-- `PrimeToPPadicProduct p` is nontrivial for every $p \in \mathbb{N}$. -/
instance nontrivial_primeToPPadicProduct (p : ℕ) : Nontrivial (PrimeToPPadicProduct p) := by
  let idx : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ p} :=
    if hp : p = 2 then ⟨⟨3, Nat.prime_three⟩, by simp [hp]⟩
    else ⟨⟨2, Nat.prime_two⟩, by simpa using Ne.symm hp⟩
  refine ⟨1, fun j ↦ if h : j = idx then h ▸ Multiplicative.ofAdd 1 else 1, fun heq ↦ ?_⟩
  have hval := congrFun heq idx; simp only [Pi.one_apply, dite_true] at hval
  exact zero_ne_one (Multiplicative.ofAdd.injective hval)

/-- `PrimeToPPadicTorus p` is nontrivial for every $p \in \mathbb{N}$. -/
instance nontrivial_primeToPPadicTorus (p : ℕ) : Nontrivial (PrimeToPPadicTorus p) :=
  inferInstance

private lemma pi_eq_prod_mulSingle_mul_ite {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ i, CommMonoid (G i)] (I : Finset ι) (x : ∀ i, G i) :
    x = (∏ i ∈ I, Pi.mulSingle i (x i)) * fun j ↦ if j ∈ I then 1 else x j := by
  funext j
  simp only [Pi.mul_apply, Finset.prod_apply]
  by_cases hj : j ∈ I
  · simp only [hj, ↓reduceIte, mul_one]
    rw [Finset.prod_eq_single j (fun b _ hbj ↦ Pi.mulSingle_eq_of_ne (Ne.symm hbj) _)
      (fun hnot ↦ absurd hj hnot), Pi.mulSingle_eq_same]
  · simp only [hj, ↓reduceIte]
    rw [Finset.prod_eq_one fun b hb ↦
      Pi.mulSingle_eq_of_ne (fun hjb : j = b ↦ hj (hjb ▸ hb)) _, one_mul]

/-- `PrimeToPPadicProduct p` satisfies `HasPrimeToPOpenQuotients p` for every prime $p$. -/
theorem hasPrimeToPOpenQuotients_primeToPPadicProduct (p : ℕ) [Fact p.Prime] :
    HasPrimeToPOpenQuotients p (PrimeToPPadicProduct p) := by
  classical
  intro U
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp U.isOpen 1 U.one_mem
  let G : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ p} → Type := fun ℓ ↦ Multiplicative ℤ_[(ℓ : ℕ)]
  have hex_n : ∀ i : I, ∃ n : ℕ,
      (PadicInt.toZModPowContinuousMonoidHom (i.1.1 : ℕ) n).toMonoidHom.ker ≤
        (U : Subgroup (PrimeToPPadicProduct p)).comap (MonoidHom.mulSingle G i.1) := fun i ↦ by
    have hopen_i : IsOpen (((U : Subgroup (PrimeToPPadicProduct p)).comap
        (MonoidHom.mulSingle G i.1) : Subgroup (G i.1)) : Set (G i.1)) :=
      U.isOpen.preimage (continuous_mulSingle i.1)
    exact PadicInt.exists_ker_toZModPow_le_of_isOpen hopen_i
  let e : I → ℕ := fun i ↦ Classical.choose (hex_n i)
  let F := ∀ i : I, Multiplicative (ZMod ((i.1.1 : ℕ) ^ e i))
  let π : PrimeToPPadicProduct p →* F :=
    { toFun := fun x i ↦ PadicInt.toZModPowContinuousMonoidHom (i.1.1 : ℕ) (e i) (x i.1)
      map_one' := _root_.funext fun _ ↦ map_one _
      map_mul' := fun x y ↦ _root_.funext fun i ↦ map_mul _ (x i.1) (y i.1) }
  have hker_le : π.ker ≤ (U : Subgroup (PrimeToPPadicProduct p)) := fun x hx ↦ by
    have hyU : (fun j ↦ if j ∈ I then 1 else x j) ∈ U := hsub fun j hj ↦ by
      simp only [Finset.mem_coe.mp hj, ↓reduceIte]; exact (hV j (Finset.mem_coe.mp hj)).2
    rw [pi_eq_prod_mulSingle_mul_ite I x]
    exact U.mul_mem ((U : Subgroup (PrimeToPPadicProduct p)).prod_mem
      fun i hi ↦ Classical.choose_spec (hex_n ⟨i, hi⟩) (congrFun hx ⟨i, hi⟩)) hyU
  let _ : ∀ i : I, NeZero ((i.1.1 : ℕ) ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) i.1.1.2.ne_zero⟩
  have : Finite F := Pi.finite
  have : Finite (PrimeToPPadicProduct p ⧸ π.ker) :=
    Finite.of_injective (QuotientGroup.kerLift π) (QuotientGroup.kerLift_injective π)
  have : π.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hdvd1 : (U : Subgroup (PrimeToPPadicProduct p)).index ∣ π.ker.index :=
    Subgroup.index_dvd_of_le hker_le
  have hdvd2 : π.ker.index ∣ Nat.card F :=
    Subgroup.card_dvd_of_injective (QuotientGroup.kerLift π) (QuotientGroup.kerLift_injective π)
  have hcardF : Nat.card F = ∏ i : I, (i.1.1 : ℕ) ^ e i := by
    let _ : ∀ i : I, Fintype (Multiplicative (ZMod ((i.1 : ℕ) ^ e i))) := fun _ ↦ inferInstance
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Fintype.card_multiplicative, ZMod.card]
  refine ⟨Subgroup.finiteIndex_of_le hker_le, fun hp ↦ ?_⟩
  have hp_prod : p ∣ ∏ i : I, (i.1.1 : ℕ) ^ e i := hcardF ▸ dvd_trans hp (dvd_trans hdvd1 hdvd2)
  obtain ⟨i, _, hi⟩ := Prime.exists_mem_finset_dvd (Fact.out : p.Prime).prime hp_prod
  exact i.1.2 ((i.1.1.2.dvd_iff_eq (Fact.out : p.Prime).ne_one).mp
    ((Fact.out : p.Prime).dvd_of_dvd_pow hi))

/-- `PrimeToPPadicTorus p` satisfies `HasPrimeToPOpenQuotients p` for every prime $p$. -/
theorem hasPrimeToPOpenQuotients_primeToPPadicTorus (p : ℕ) [Fact p.Prime] :
    HasPrimeToPOpenQuotients p (PrimeToPPadicTorus p) :=
  (hasPrimeToPOpenQuotients_primeToPPadicProduct p).prod
    (hasPrimeToPOpenQuotients_primeToPPadicProduct p)

/-- `PrimeToPPadicProduct p` satisfies `HasFiniteBoundedExpContChars k` into any discrete
commutative domain $k$. -/
theorem hasFiniteBoundedExpContChars_primeToPPadicProduct (k : Type v) (p : ℕ) [CommRing k]
    [IsDomain k] [TopologicalSpace k] [DiscreteTopology k] :
    HasFiniteBoundedExpContChars k (PrimeToPPadicProduct p) := by
  classical
  intro n hn
  have : NeZero n := ⟨hn.ne'⟩
  let Idx := {ℓ : Nat.Primes // (ℓ : ℕ) ≠ p}
  let DivIdx := {i : Idx // (i.1 : ℕ) ∣ n}
  have : Finite DivIdx := Finite.of_injective
    (fun u : DivIdx ↦ (⟨(u.1.1 : ℕ), Nat.lt_succ_of_le (Nat.le_of_dvd hn u.2)⟩ : Fin (n + 1)))
    fun _ _ heq ↦ Subtype.ext (Subtype.ext (Subtype.ext (congrArg Fin.val heq)))
  let G : Idx → Type := fun ℓ ↦ Multiplicative ℤ_[(ℓ.1 : ℕ)]
  let coordHom (i : Idx) : G i →ₜ* (∀ ℓ, G ℓ) :=
    { MonoidHom.mulSingle G i with continuous_toFun := continuous_mulSingle i }
  let evalDiv : {χ : PrimeToPPadicProduct p →ₜ* kˣ | ∀ x, χ x ^ n = 1} →
      (DivIdx → rootsOfUnity n k) := fun χ u ↦
    ⟨χ.1 (coordHom u.1 (Multiplicative.ofAdd 1)), (mem_rootsOfUnity n _).mpr (χ.2 _)⟩
  refine Finite.of_injective evalDiv fun χ₁ χ₂ heq ↦ ?_
  let δ : PrimeToPPadicProduct p →ₜ* kˣ := χ₁.1 * (χ₂.1)⁻¹
  have hδ_pow : ∀ x, δ x ^ n = 1 := fun x ↦ by
    change (χ₁.1 x * (χ₂.1 x)⁻¹) ^ n = 1
    rw [mul_pow, inv_pow, χ₁.2 x, χ₂.2 x, inv_one, mul_one]
  have hδ_coord : ∀ (i : Idx) (z : Multiplicative ℤ_[(i.1 : ℕ)]), δ (Pi.mulSingle i z) = 1 := by
    intro i z
    let δᵢ : Multiplicative ℤ_[(i.1 : ℕ)] →ₜ* kˣ := δ.comp (coordHom i)
    have hδᵢ : δᵢ = 1 := by
      by_cases hdvd : (i.1 : ℕ) ∣ n
      · have hu := congrArg (fun f : DivIdx → rootsOfUnity n k ↦ (f ⟨i, hdvd⟩).1) heq
        dsimp only [evalDiv] at hu
        exact (PadicInt.continuousMonoidHom_padic_ext_iff (i.1 : ℕ) δᵢ 1).mpr
          (show χ₁.1 (coordHom i (Multiplicative.ofAdd 1)) *
            (χ₂.1 (coordHom i (Multiplicative.ofAdd 1)))⁻¹ = 1 by rw [hu, mul_inv_cancel])
      · obtain ⟨m, φ, hφ⟩ := PadicInt.exists_factor_toZModPow_of_continuous (i.1 : ℕ) δᵢ
        have h1_pow : δᵢ (Multiplicative.ofAdd 1) ^ ((i.1 : ℕ) ^ m) = 1 := by
          rw [← map_pow, hφ, map_pow]
          have hz : PadicInt.toZModPowContinuousMonoidHom (i.1 : ℕ) m (Multiplicative.ofAdd 1) ^
              ((i.1 : ℕ) ^ m) = 1 := by
            rw [PadicInt.toZModPowContinuousMonoidHom_apply, ← ofAdd_nsmul, toAdd_ofAdd, map_one,
              nsmul_one, ZMod.natCast_self, ofAdd_zero]
          rw [hz, map_one]
        have hcop := ((i.1.2.coprime_iff_not_dvd).mpr hdvd).pow_left m
        have hord := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd
          (orderOf_dvd_of_pow_eq_one h1_pow)
          (orderOf_dvd_of_pow_eq_one (hδ_pow (coordHom i (Multiplicative.ofAdd 1)))))
        exact (PadicInt.continuousMonoidHom_padic_ext_iff (i.1 : ℕ) δᵢ 1).mpr
          (orderOf_eq_one_iff.mp hord)
    exact congrArg (fun f : Multiplicative ℤ_[(i.1 : ℕ)] →ₜ* kˣ ↦ f z) hδᵢ
  refine Subtype.ext (ContinuousMonoidHom.ext fun x ↦ mul_inv_eq_one.mp (?_ : δ x = 1))
  have hopen1 : IsOpen (δ ⁻¹' ({1} : Set kˣ)) :=
    (isOpen_discrete ({1} : Set kˣ)).preimage δ.continuous
  obtain ⟨I, W, hW, hsub⟩ := isOpen_pi_iff.mp hopen1 1 (by simp)
  have hδ_y : δ (fun j ↦ if j ∈ I then 1 else x j) = 1 := hsub fun j hj ↦ by
    simp only [Finset.mem_coe.mp hj, ↓reduceIte]; exact (hW j (Finset.mem_coe.mp hj)).2
  rw [pi_eq_prod_mulSingle_mul_ite I x, map_mul, map_prod, hδ_y, mul_one]
  exact Finset.prod_eq_one fun i _ ↦ hδ_coord i (x i)

/-- `PrimeToPPadicTorus p` satisfies `HasFiniteBoundedExpContChars k` into any discrete
commutative domain $k$. -/
theorem hasFiniteBoundedExpContChars_primeToPPadicTorus (k : Type v) (p : ℕ) [CommRing k]
    [IsDomain k] [TopologicalSpace k] [DiscreteTopology k] :
    HasFiniteBoundedExpContChars k (PrimeToPPadicTorus p) :=
  (hasFiniteBoundedExpContChars_primeToPPadicProduct k p).prod
    (hasFiniteBoundedExpContChars_primeToPPadicProduct k p)

end PrimeToPPadicInstances

end TopologicalGroup

namespace Rep

section MatrixIsoClassEquiv

universe u v

/-- Continuous matrix representation attached to `M : Rep.{v} k G` and
`eB : M.V ≃ₗ[k] (Fin r → k)`. -/
noncomputable def matrixRepOfBasis {k : Type v} [Field k] [TopologicalSpace k]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {r : ℕ}
    (M : Rep.{v} k G) (hM : M.IsFinDimContDiscrete) (eB : M.V ≃ₗ[k] (Fin r → k)) :
    G →ₜ* Matrix.GeneralLinearGroup (Fin r) k :=
  let φ : G →* Matrix.GeneralLinearGroup (Fin r) k :=
    ((Matrix.GeneralLinearGroup.toLin (n := Fin r) (R := k)).symm.toMonoidHom.comp
      (LinearMap.GeneralLinearGroup.congrLinearEquiv eB).toMonoidHom).comp
      (MonoidHom.toHomUnits M.ρ)
  ⟨φ, φ.continuous_of_isOpen_ker <| Subgroup.isOpen_mono (fun g hg ↦ by
    rw [MonoidHom.mem_ker]
    have h1 : MonoidHom.toHomUnits M.ρ g = 1 := Units.ext hg
    simp only [φ, MonoidHom.comp_apply, h1, map_one]) hM.2⟩

/-- Coordinate action of the basis-attached matrix representation `matrixRepOfBasis M hM eB`. -/
theorem toLin_matrixRepOfBasis_apply {k : Type v} [Field k] [TopologicalSpace k]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {r : ℕ}
    (M : Rep.{v} k G) (hM : M.IsFinDimContDiscrete) (eB : M.V ≃ₗ[k] (Fin r → k))
    (g : G) (v : Fin r → k) :
    (Matrix.GeneralLinearGroup.toLin (n := Fin r) (R := k) (matrixRepOfBasis M hM eB g)).val v =
      eB (M.ρ g (eB.symm v)) := by
  simp only [matrixRepOfBasis, ContinuousMonoidHom.coe_mk, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  rfl

/-- Canonical bijection between $\mathrm{GL}_r(k)$-conjugacy classes of continuous matrix
representations and $r$-dimensional isomorphism classes in `FinDimContDiscreteIsoClass k G`. -/
noncomputable def contMatrixRepIsoClassEquiv (k : Type v) [Field k] [TopologicalSpace k]
    [DiscreteTopology k] (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (r : ℕ) :
    ContMatrixRepIsoClass k G r ≃
      {c : FinDimContDiscreteIsoClass k G // finrankIsoClass c = r} where
  toFun := Quotient.lift
    (fun ρ ↦ ⟨⟦⟨ofMatrixHom ρ.toMonoidHom, isFinDimContDiscrete_ofMatrixRep ρ⟩⟧,
      Module.finrank_fin_fun k⟩)
    fun ρ₁ ρ₂ ⟨P, hP⟩ ↦ Subtype.ext <| Quotient.sound ⟨Rep.mkIso <| .mk
      (Matrix.GeneralLinearGroup.toLin P).toLinearEquiv
        fun g ↦ LinearMap.ext fun (v : Fin r → k) ↦ by
        change (P : Matrix (Fin r) (Fin r) k).mulVec ((ρ₁ g : Matrix (Fin r) (Fin r) k).mulVec v) =
          (ρ₂ g : Matrix (Fin r) (Fin r) k).mulVec ((P : Matrix (Fin r) (Fin r) k).mulVec v)
        have hm : (ρ₁ g : Matrix (Fin r) (Fin r) k) =
            (P⁻¹ : Matrix.GeneralLinearGroup (Fin r) k) *
              (ρ₂ g : Matrix (Fin r) (Fin r) k) * (P : Matrix (Fin r) (Fin r) k) := by
          rw [hP g, Units.val_mul, Units.val_mul]
        rw [hm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        congr 1; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.mul_inv, Matrix.one_mul]⟩
  invFun x := Quotient.lift
    (fun (M : {M : Rep.{v} k G // M.IsFinDimContDiscrete}) ↦
      if hdim : Module.finrank k M.1 = r then
        let _ : Module.Finite k M.1 := M.2.1
        ⟦matrixRepOfBasis M.1 M.2
          (LinearEquiv.ofFinrankEq M.1.V (Fin r → k) (hdim.trans (Module.finrank_fin_fun k).symm))⟧
      else ⟦1⟧)
    (s := finDimContDiscreteSetoid k G) (fun M₁ M₂ ⟨eIso⟩ ↦ by
      have hfeq : Module.finrank k M₁.1 = Module.finrank k M₂.1 :=
        (Representation.equivOfIso eIso).toLinearEquiv.finrank_eq
      by_cases h₁ : Module.finrank k M₁.1 = r
      · have h₂ : Module.finrank k M₂.1 = r := hfeq.symm.trans h₁
        simp only [h₁, h₂, ↓reduceDIte]
        have : Module.Finite k M₁.1 := M₁.2.1
        have : Module.Finite k M₂.1 := M₂.2.1
        let eB₁ := LinearEquiv.ofFinrankEq M₁.1.V (Fin r → k)
          (h₁.trans (Module.finrank_fin_fun k).symm)
        let eB₂ := LinearEquiv.ofFinrankEq M₂.1.V (Fin r → k)
          (h₂.trans (Module.finrank_fin_fun k).symm)
        let eC := eB₁.symm.trans ((Representation.equivOfIso eIso).toLinearEquiv.trans eB₂)
        let P := (Matrix.GeneralLinearGroup.toLin (n := Fin r) (R := k)).symm
          (LinearMap.GeneralLinearGroup.ofLinearEquiv eC)
        refine Quotient.sound ⟨P, fun g ↦ (Matrix.GeneralLinearGroup.toLin (n := Fin r)
          (R := k)).injective ?_⟩
        simp only [P, matrixRepOfBasis, ContinuousMonoidHom.coe_mk, MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom, map_mul, map_inv, MulEquiv.apply_symm_apply]
        refine Units.ext (LinearMap.ext fun v ↦ ?_)
        change eB₁ (M₁.1.ρ g (eB₁.symm v)) =
          eC.symm (eB₂ (M₂.1.ρ g (eB₂.symm (eC v))))
        dsimp only [eC, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
          LinearEquiv.symm_symm]
        simp only [LinearEquiv.symm_apply_apply]
        congr 1
        change M₁.1.ρ g (eB₁.symm v) = eIso.inv.hom (M₂.1.ρ g (eIso.hom.hom (eB₁.symm v)))
        rw [← Rep.hom_comm_apply eIso.hom g (eB₁.symm v), Rep.inv_hom_apply M₁.1 M₂.1 eIso]
      · have h₂ : Module.finrank k M₂.1 ≠ r := fun h ↦ h₁ (hfeq.trans h)
        simp only [h₁, h₂, ↓reduceDIte]) x.1
  left_inv := Quotient.ind fun ρ ↦ by
    have hdim : Module.finrank k (ofMatrixHom ρ.toMonoidHom) = r := Module.finrank_fin_fun k
    dsimp only [Quotient.lift_mk]; simp only [hdim, ↓reduceDIte]
    have : Module.Finite k (ofMatrixHom ρ.toMonoidHom) :=
      inferInstanceAs (Module.Finite k (Fin r → k))
    let eB := LinearEquiv.ofFinrankEq (ofMatrixHom ρ.toMonoidHom).V (Fin r → k)
      (hdim.trans (Module.finrank_fin_fun k).symm)
    let eB' : (Fin r → k) ≃ₗ[k] (Fin r → k) := eB
    let P := (Matrix.GeneralLinearGroup.toLin (n := Fin r) (R := k)).symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv eB')
    refine Quotient.sound ⟨P⁻¹, fun g ↦ (Matrix.GeneralLinearGroup.toLin (n := Fin r)
      (R := k)).injective ?_⟩
    simp only [P, matrixRepOfBasis, ContinuousMonoidHom.coe_mk, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, map_mul, map_inv, inv_inv, MulEquiv.apply_symm_apply]
    exact Units.ext (LinearMap.ext fun _ ↦ rfl)
  right_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| by
    revert hc; refine Quotient.inductionOn c fun M hdim ↦ ?_
    have hdim' : Module.finrank k M.1 = r := hdim
    dsimp only [Quotient.lift_mk]; simp only [hdim', ↓reduceDIte]
    have : Module.Finite k M.1 := M.2.1
    let eB := LinearEquiv.ofFinrankEq M.1.V (Fin r → k)
      (hdim'.trans (Module.finrank_fin_fun k).symm)
    refine Quotient.sound ⟨Rep.mkIso <| .mk eB.symm fun g ↦ LinearMap.ext fun (v : Fin r → k) ↦ ?_⟩
    change eB.symm ((Matrix.GeneralLinearGroup.toLin (n := Fin r) (R := k)
      (matrixRepOfBasis M.1 M.2 eB g)).val v) = M.1.ρ g (eB.symm v)
    rw [toLin_matrixRepOfBasis_apply, eB.symm_apply_apply]

/-- Evaluation of `contMatrixRepIsoClassEquiv` on the conjugacy class `⟦ρ⟧`. -/
@[simp, grind =]
theorem contMatrixRepIsoClassEquiv_mk (k : Type v) [Field k] [TopologicalSpace k]
    [DiscreteTopology k] (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (r : ℕ) (ρ : G →ₜ* Matrix.GeneralLinearGroup (Fin r) k) :
    (contMatrixRepIsoClassEquiv k G r ⟦ρ⟧).1 =
      ⟦⟨ofMatrixHom ρ.toMonoidHom, isFinDimContDiscrete_ofMatrixRep ρ⟩⟧ := rfl

/-- `contMatrixRepIsoClassEquiv` intertwines `frobTwistMatrixIsoClass` and `frobTwistIsoClass`. -/
theorem contMatrixRepIsoClassEquiv_frobTwist (k : Type v) (p e : ℕ) [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (r : ℕ)
    (q : ContMatrixRepIsoClass k G r) :
    (contMatrixRepIsoClassEquiv k G r (frobTwistMatrixIsoClass k p e r q)).1 =
      frobTwistIsoClass k p e (contMatrixRepIsoClassEquiv k G r q).1 :=
  Quotient.inductionOn q fun ρ ↦ Quotient.sound ⟨Rep.mkIso <| .mk
    (FrobTwistSpace.piFinLinearEquiv p e r).symm fun g ↦ LinearMap.ext fun (w : Fin r → k) ↦
      FrobTwistSpace.ext <| _root_.funext fun i ↦ by
        let σ := iterateFrobeniusEquiv k p e
        change σ.symm (((Matrix.GeneralLinearGroup.frobTwistMatrixRep p e ρ g :
            Matrix (Fin r) (Fin r) k).mulVec w) i) =
          ((ρ g : Matrix (Fin r) (Fin r) k).mulVec (fun j ↦ σ.symm (w j))) i
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, Matrix.GeneralLinearGroup.frobTwistMatrixRep_apply,
          Matrix.GeneralLinearGroup.val_frobTwistHom_apply]
        change σ.symm (σ ((ρ g : Matrix (Fin r) (Fin r) k) i j)) * σ.symm (w j) = _
        rw [σ.symm_apply_apply]⟩

end MatrixIsoClassEquiv

end Rep
