module

public import Mathlib.Topology.Algebra.PontryaginDual

import PaperLib.Topology.Algebra.Group.BohrTopology
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Characters of Product Tori, Divisible Circle Extension, and Cylinder Bases

For an arbitrary index type $\iota$, the compact abelian product torus $\mathbb{T}^\iota$
(`ι → Circle`) has Pontryagin dual canonically isomorphic to the free abelian group
$\mathbb{Z}^{(\iota)}$ (`Multiplicative (ι →₀ ℤ)`), via finite-product monomial characters
$z \mapsto \prod_{i \in \mathrm{supp}(m)} z_i^{m_i}$. In particular, every nontrivial continuous
character on $\mathbb{T}^\iota$ is a nonempty finite product of nonzero integer powers of coordinate
projections.

Using the divisibility of $\mathbb{R}/\mathbb{Z}$
(`PaperLib.Topology.Algebra.Group.BohrTopology`) and the canonical topological isomorphism
$\mathbb{R}/\mathbb{Z} \simeqₜ+ \mathrm{Additive}(\mathbb{T})$
(`PaperLib.Topology.Algebra.Group.ComfortRoss`), this module also provides algebraic
$\mathbb{T}$-valued character extension and separation for arbitrary commutative groups, together
with the topological group isomorphism
$$(\widehat{\Gamma})^\iota \simeqₜ* \mathrm{Hom}_{\mathrm{cont}}(\Gamma, \mathbb{T}^\iota)$$
for discrete commutative groups $\Gamma$ and the cylinder-set topological basis characterization on
product spaces $\iota \to X$. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.PontryaginDual.circlePiCharacter`: finite-support monomial character on `ι → Circle`
  indexed by `m : ι →₀ ℤ`.
* `PaperLib.PontryaginDual.circlePiCharacters`: group isomorphism
  `Multiplicative (ι →₀ ℤ) ≃* PontryaginDual (ι → Circle)`.
* `PaperLib.PontryaginDual.piToHomPiEquiv`: topological group isomorphism
  `(ι → PontryaginDual Γ) ≃ₜ* (Γ →ₜ* (ι → Circle))` for discrete commutative groups `Γ`.
* `PaperLib.PontryaginDual.cylinderSet`: finite cylinder set `{h : ι → X | ∀ p ∈ Λ, h p.1 ∈ p.2}`
  in a product space `ι → X`.

## Main results

* `PaperLib.PontryaginDual.circlePiCharacter_def`,
  `PaperLib.PontryaginDual.circlePiCharacter_apply`,
  `PaperLib.PontryaginDual.circlePiCharacter_zero`,
  `PaperLib.PontryaginDual.circlePiCharacter_add`,
  `PaperLib.PontryaginDual.circlePiCharacter_neg`,
  `PaperLib.PontryaginDual.circlePiCharacter_single`,
  `PaperLib.PontryaginDual.circlePiCharacter_mulSingle`: algebraic and coordinate-evaluation API
  for `circlePiCharacter`.
* `PaperLib.PontryaginDual.circlePiCharacter_injective`,
  `PaperLib.PontryaginDual.circlePiCharacter_surjective`,
  `PaperLib.PontryaginDual.circlePiCharacters_apply`,
  `PaperLib.PontryaginDual.circlePiCharacters_ofAdd`,
  `PaperLib.PontryaginDual.circlePiCharacters_symm_circlePiCharacter`,
  `PaperLib.PontryaginDual.circlePiCharacters_symm_apply`: bijectivity and evaluation API for
  `circlePiCharacters`.
* `PaperLib.PontryaginDual.eq_finset_zpow_of_ne_one`,
  `PaperLib.PontryaginDual.exists_finset_zpow_eq_of_ne_one`: representation of every nontrivial
  character on `ι → Circle` as a nonempty finite product of nonzero powers of coordinates.
* `PaperLib.PontryaginDual.piToHomPiEquiv_apply`,
  `PaperLib.PontryaginDual.piToHomPiEquiv_symm_apply`: coordinatewise evaluation formulas for
  `piToHomPiEquiv`.
* `PaperLib.PontryaginDual.cylinderSet_def`, `PaperLib.PontryaginDual.mem_cylinderSet_iff`,
  `PaperLib.PontryaginDual.isTopologicalBasis_cylinderSet`,
  `PaperLib.PontryaginDual.isTopologicalBasis_cylinderSet_of_isTopologicalBasis`: finite cylinder
  sets and basis characterization for product topologies `ι → X`.
* `PaperLib.CommGroup.exists_monoidHom_circle_comp_eq`,
  `PaperLib.CommGroup.exists_monoidHom_circle_apply_ne_one`: character extension along injective
  homomorphisms and algebraic character separation into `Circle`.
* Concrete witnesses `PaperLib.PontryaginDual.circlePiCharacter_nontrivial_circle` and
  `PaperLib.PontryaginDual.not_circlePiCharacter_proj_eq_one`.

## References

* W. Rudin, *Fourier Analysis on Groups*, John Wiley & Sons, New York, 1990.
  DOI: `10.1002/9781118165621`.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, Chapman and Hall/CRC, Boca Raton, FL,
  2015. DOI: `10.1201/b19172`.
* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*, 2nd ed., Grundlehren der mathematischen
  Wissenschaften 115, Springer-Verlag, New York, 1979. DOI: `10.1007/978-1-4419-8638-2`.
* C. C. Graham and O. C. McGehee, *Essays in Commutative Harmonic Analysis*, Springer, New York,
  1979. DOI: `10.1007/978-1-4612-9976-9`.
* C. C. Graham and K. E. Hare, *$\varepsilon$-Kronecker and $I_0$ sets in abelian groups, I:
  arithmetic properties of $\varepsilon$-Kronecker sets*, Math. Proc. Cambridge Philos. Soc.
  (2006). DOI: `10.1017/s0305004105009059`.
* H. Weyl, *Über die Gleichverteilung von Zahlen mod. Eins*, Math. Ann. (1916).
  DOI: `10.1007/bf01475864`.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped Real

namespace PaperLib

/-! ### 1. Continuous Characters of Arbitrary Product Tori -/

namespace PontryaginDual

section ProductTorusCharacters

private def restrictMulSingle {ι : Type*} [DecidableEq ι]
    (χ : _root_.PontryaginDual (ι → Circle)) (i : ι) : Circle →ₜ* Circle where
  toFun z := χ (Pi.mulSingle i z)
  map_one' := by rw [Pi.mulSingle_one, _root_.map_one]
  map_mul' x y := by rw [Pi.mulSingle_mul (f := fun _ : ι ↦ Circle) i, _root_.map_mul]
  continuous_toFun := χ.continuous.comp (continuous_mulSingle (A := fun _ : ι ↦ Circle) i)

/-- The finite-product monomial character on `ι → Circle` associated with a finitely supported
exponent family `m : ι →₀ ℤ`, sending `z` to `∏ i ∈ m.support, z i ^ m i`. -/
@[expose]
def circlePiCharacter {ι : Type*} (m : ι →₀ ℤ) : _root_.PontryaginDual (ι → Circle) where
  toFun z := m.prod (fun i k ↦ z i ^ k)
  map_one' := by simp [Finsupp.prod]
  map_mul' x y := by simp [Finsupp.prod, mul_zpow, Finset.prod_mul_distrib]
  continuous_toFun := by
    change Continuous (fun z : ι → Circle ↦ ∏ i ∈ m.support, z i ^ m i)
    exact continuous_finsetProd m.support fun i _ ↦
      (continuous_zpow (m i)).comp (continuous_apply i)

/-- Unfolding lemma for `PaperLib.PontryaginDual.circlePiCharacter`. -/
theorem circlePiCharacter_def {ι : Type*} (m : ι →₀ ℤ) :
    (circlePiCharacter m : (ι → Circle) → Circle) =
      fun z ↦ m.prod (fun i k ↦ z i ^ k) := rfl

@[simp, grind =]
theorem circlePiCharacter_apply {ι : Type*} (m : ι →₀ ℤ) (z : ι → Circle) :
    circlePiCharacter m z = m.prod (fun i k ↦ z i ^ k) := rfl

@[simp]
theorem circlePiCharacter_zero {ι : Type*} :
    circlePiCharacter (0 : ι →₀ ℤ) = 1 := by
  refine _root_.PontryaginDual.ext fun _ ↦ ?_
  simp [Finsupp.prod_zero_index]

@[simp]
theorem circlePiCharacter_add {ι : Type*} (m₁ m₂ : ι →₀ ℤ) :
    circlePiCharacter (m₁ + m₂) = circlePiCharacter m₁ * circlePiCharacter m₂ := by
  refine _root_.PontryaginDual.ext fun z ↦ ?_
  simp only [circlePiCharacter_apply]
  exact Finsupp.prod_add_index' (f := m₁) (g := m₂) (h := fun i k ↦ z i ^ k)
    (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _)

@[simp]
theorem circlePiCharacter_neg {ι : Type*} (m : ι →₀ ℤ) :
    circlePiCharacter (-m) = (circlePiCharacter m)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← circlePiCharacter_add, neg_add_cancel, circlePiCharacter_zero]

@[simp 1100]
theorem circlePiCharacter_single {ι : Type*} (i : ι) (k : ℤ) (z : ι → Circle) :
    circlePiCharacter (Finsupp.single i k) z = z i ^ k := by
  rw [circlePiCharacter_apply, Finsupp.prod_single_index (zpow_zero _)]

/-- Evaluating `circlePiCharacter m` on a single-coordinate element `Pi.mulSingle i z` yields
`z ^ m i`. -/
theorem circlePiCharacter_mulSingle {ι : Type*} [DecidableEq ι] (m : ι →₀ ℤ) (i : ι)
    (z : Circle) :
    circlePiCharacter m (Pi.mulSingle i z) = z ^ m i := by
  rw [circlePiCharacter_apply]
  by_cases hi : i ∈ m.support
  · rw [Finsupp.prod, Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.mulSingle_eq_of_ne hji]
    · exact fun h ↦ (h hi).elim
  · rw [Finsupp.notMem_support_iff.mp hi, zpow_zero, Finsupp.prod]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [Pi.mulSingle_eq_of_ne hji]

/-- Distinct finitely supported exponent families define distinct continuous characters on
`ι → Circle`. -/
theorem circlePiCharacter_injective {ι : Type*} :
    Injective (circlePiCharacter (ι := ι)) := by
  classical
  intro m₁ m₂ h
  ext i
  let ψ : Circle →ₜ* Circle := restrictMulSingle (circlePiCharacter m₁) i
  have h1 : ∀ z : Circle, ψ z = z ^ m₁ i := fun z ↦ circlePiCharacter_mulSingle m₁ i z
  have h2 : ∀ z : Circle, ψ z = z ^ m₂ i := fun z ↦ by
    change circlePiCharacter m₁ (Pi.mulSingle i z) = z ^ m₂ i
    rw [h]
    exact circlePiCharacter_mulSingle m₂ i z
  exact (ContinuousMonoidHom.existsUnique_circle_eq_zpow ψ).unique h1 h2

/-- Every continuous character on `ι → Circle` is a finite-support monomial character
`circlePiCharacter m` for some `m : ι →₀ ℤ`. -/
theorem circlePiCharacter_surjective {ι : Type*} :
    Surjective (circlePiCharacter (ι := ι)) := by
  classical
  intro χ
  have hQ_mem : Circle.centeredArc (π / 2) ∈ 𝓝 (1 : Circle) :=
    (Circle.isOpen_centeredArc (π / 2)).mem_nhds ⟨0, by simp [Real.pi_pos], Circle.exp_zero⟩
  have hpre : χ ⁻¹' Circle.centeredArc (π / 2) ∈ 𝓝 (1 : ι → Circle) :=
    χ.continuous.continuousAt.preimage_mem_nhds (by simpa [_root_.map_one] using hQ_mem)
  rw [nhds_pi, Filter.mem_pi] at hpre
  rcases hpre with ⟨I, hI_fin, t, ht_nhds, ht_sub⟩
  let F : Finset ι := hI_fin.toFinset
  have hker : ∀ y : ι → Circle, (∀ i ∈ F, y i = 1) → χ y = 1 := fun y hy ↦ by
    refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
    rw [← _root_.map_pow]
    refine ht_sub fun i hiI ↦ ?_
    have hiF : i ∈ F := hI_fin.mem_toFinset.mpr hiI
    have hyi : (y ^ n) i = 1 := by simp [hy i hiF]
    rw [hyi]
    exact mem_of_mem_nhds (ht_nhds i)
  let n : ι → ℤ := fun i ↦
    (ContinuousMonoidHom.existsUnique_circle_eq_zpow (restrictMulSingle χ i)).choose
  have hn_spec : ∀ (i : ι) (z : Circle), χ (Pi.mulSingle i z) = z ^ n i := fun i z ↦
    (ContinuousMonoidHom.existsUnique_circle_eq_zpow (restrictMulSingle χ i)).choose_spec.1 z
  have hn_zero : ∀ i, i ∉ F → n i = 0 := fun i hiF ↦ by
    have htriv : ∀ z : Circle, (restrictMulSingle χ i) z = z ^ (0 : ℤ) := fun z ↦ by
      rw [zpow_zero]
      refine hker (Pi.mulSingle i z) fun j hjF ↦ ?_
      have hji : j ≠ i := fun h ↦ hiF (h ▸ hjF)
      exact Pi.mulSingle_eq_of_ne (M := fun _ : ι ↦ Circle) hji z
    exact (ContinuousMonoidHom.existsUnique_circle_eq_zpow
      (restrictMulSingle χ i)).unique (hn_spec i) htriv
  let m : ι →₀ ℤ := Finsupp.onFinset F n fun i hni ↦ by
    by_contra hiF
    exact hni (hn_zero i hiF)
  refine ⟨m, ?_⟩
  refine _root_.PontryaginDual.ext fun x ↦ ?_
  let p : ι → Circle := ∏ i ∈ F, Pi.mulSingle i (x i)
  have hp_eq : ∀ j ∈ F, p j = x j := fun j hjF ↦ by
    change (∏ i ∈ F, Pi.mulSingle i (x i)) j = x j
    rw [Finset.prod_apply, Finset.prod_pi_mulSingle]
    simp [hjF]
  have hker_diff : χ (x * p⁻¹) = 1 := hker (x * p⁻¹) fun j hjF ↦ by
    simp [hp_eq j hjF]
  have hχx : χ x = χ p := by
    rw [_root_.map_mul, _root_.map_inv, mul_inv_eq_one] at hker_diff
    exact hker_diff
  rw [hχx]
  symm
  calc
    χ p = χ (∏ i ∈ F, Pi.mulSingle i (x i)) := rfl
    _ = ∏ i ∈ F, χ (Pi.mulSingle i (x i)) := _root_.map_prod χ _ F
    _ = ∏ i ∈ F, x i ^ n i := Finset.prod_congr rfl fun i _ ↦ hn_spec i (x i)
    _ = ∏ i ∈ F, x i ^ m i := rfl
    _ = m.prod (fun i k ↦ x i ^ k) :=
      (Finsupp.prod_of_support_subset m Finsupp.support_onFinset_subset _ fun _ _ ↦
        zpow_zero _).symm
    _ = circlePiCharacter m x := rfl

/-- The canonical group isomorphism `Multiplicative (ι →₀ ℤ) ≃* PontryaginDual (ι → Circle)`
identifying continuous characters on `ι → Circle` with finitely supported integer exponent
families. -/
@[expose]
def circlePiCharacters {ι : Type*} :
    Multiplicative (ι →₀ ℤ) ≃* _root_.PontryaginDual (ι → Circle) :=
  MulEquiv.ofBijective
    ({ toFun := fun m ↦ circlePiCharacter m.toAdd
       map_one' := circlePiCharacter_zero
       map_mul' := fun m₁ m₂ ↦ circlePiCharacter_add m₁.toAdd m₂.toAdd } :
      Multiplicative (ι →₀ ℤ) →* _root_.PontryaginDual (ι → Circle))
    ⟨fun _ _ h ↦ Multiplicative.toAdd.injective (circlePiCharacter_injective h),
      circlePiCharacter_surjective⟩

@[simp]
theorem circlePiCharacters_apply {ι : Type*} (m : Multiplicative (ι →₀ ℤ)) :
    circlePiCharacters m = circlePiCharacter m.toAdd := rfl

@[simp]
theorem circlePiCharacters_ofAdd {ι : Type*} (m : ι →₀ ℤ) :
    circlePiCharacters (Multiplicative.ofAdd m) = circlePiCharacter m := rfl

@[simp]
theorem circlePiCharacters_symm_circlePiCharacter {ι : Type*} (m : ι →₀ ℤ) :
    circlePiCharacters.symm (circlePiCharacter m) = Multiplicative.ofAdd m :=
  circlePiCharacters.symm_apply_apply (Multiplicative.ofAdd m)

@[simp]
theorem circlePiCharacters_symm_apply {ι : Type*}
    (χ : _root_.PontryaginDual (ι → Circle)) :
    circlePiCharacter (circlePiCharacters.symm χ).toAdd = χ :=
  circlePiCharacters.apply_symm_apply χ

/-- Canonical support decomposition of any nontrivial continuous character `χ` on `ι → Circle` via
`m := (circlePiCharacters.symm χ).toAdd` and `F := m.support`. -/
theorem eq_finset_zpow_of_ne_one {ι : Type*} {χ : _root_.PontryaginDual (ι → Circle)}
    (hχ : χ ≠ 1) :
    let m : ι →₀ ℤ := (circlePiCharacters.symm χ).toAdd
    m.support.Nonempty ∧ (∀ i ∈ m.support, m i ≠ 0) ∧
      ∀ x : ι → Circle, χ x = ∏ i ∈ m.support, x i ^ m i := by
  intro m
  have hm_ne : m ≠ 0 := by
    intro hm0
    apply hχ
    rw [← circlePiCharacters_symm_apply χ]
    change circlePiCharacter m = 1
    rw [hm0, circlePiCharacter_zero]
  refine ⟨Finsupp.support_nonempty_iff.mpr hm_ne, fun i hi ↦ Finsupp.mem_support_iff.mp hi,
    fun x ↦ ?_⟩
  conv_lhs => rw [← circlePiCharacters_symm_apply χ]
  rfl

/-- Every nontrivial continuous character `χ` on `ι → Circle` equals a nonempty finite product
`∏ i ∈ F, x i ^ n i` with `n i ≠ 0` for all `i ∈ F`. -/
theorem exists_finset_zpow_eq_of_ne_one {ι : Type*}
    {χ : _root_.PontryaginDual (ι → Circle)} (hχ : χ ≠ 1) :
    ∃ (F : Finset ι) (n : ι → ℤ), F.Nonempty ∧ (∀ i ∈ F, n i ≠ 0) ∧
      ∀ x : ι → Circle, χ x = ∏ i ∈ F, x i ^ n i :=
  ⟨(circlePiCharacters.symm χ).toAdd.support, (circlePiCharacters.symm χ).toAdd,
    eq_finset_zpow_of_ne_one hχ⟩

end ProductTorusCharacters

/-! ### 2. Topological Isomorphism and Cylinder Basis for Discrete Duals -/

section DiscreteDualProduct

/-- For a discrete commutative group `Γ` and any index type `ι`, the product of dual groups
`ι → PontryaginDual Γ` is canonically topologically isomorphic to `Γ →ₜ* (ι → Circle)` via
coordinatewise evaluation `h ↦ (γ ↦ (i ↦ h i γ))`. -/
@[expose]
def piToHomPiEquiv (ι Γ : Type*) [_root_.CommGroup Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] :
    (ι → _root_.PontryaginDual Γ) ≃ₜ* (Γ →ₜ* (ι → Circle)) where
  toFun h :=
    { toFun := fun γ i ↦ h i γ
      map_one' := funext fun i ↦ _root_.map_one (h i)
      map_mul' := fun γ₁ γ₂ ↦ funext fun i ↦ _root_.map_mul (h i) γ₁ γ₂
      continuous_toFun := continuous_of_discreteTopology }
  invFun φ i :=
    { toFun := fun γ ↦ φ γ i
      map_one' := by simp
      map_mul' := fun γ₁ γ₂ ↦ by simp
      continuous_toFun := continuous_of_discreteTopology }
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    have hIndP : IsInducing (fun (φ : Γ →ₜ* (ι → Circle)) (γ : Γ) ↦ φ γ) :=
      (ContinuousMonoidHom.isClosedEmbedding_coe (A := Γ) (B := ι → Circle)).isInducing
    have hIndD : IsInducing (X := _root_.PontryaginDual Γ) (fun χ γ ↦ χ γ) :=
      (ContinuousMonoidHom.isClosedEmbedding_coe (A := Γ) (B := Circle)).isInducing
    rw [hIndP.continuous_iff]
    refine continuous_pi fun γ ↦ continuous_pi fun i ↦ ?_
    exact (continuous_apply γ).comp (hIndD.continuous.comp (continuous_apply i))
  continuous_invFun := by
    have hIndP : IsInducing (fun (φ : Γ →ₜ* (ι → Circle)) (γ : Γ) ↦ φ γ) :=
      (ContinuousMonoidHom.isClosedEmbedding_coe (A := Γ) (B := ι → Circle)).isInducing
    have hIndD : IsInducing (X := _root_.PontryaginDual Γ) (fun χ γ ↦ χ γ) :=
      (ContinuousMonoidHom.isClosedEmbedding_coe (A := Γ) (B := Circle)).isInducing
    refine continuous_pi fun i ↦ hIndD.continuous_iff.mpr <| continuous_pi fun γ ↦ ?_
    exact (continuous_apply i).comp ((continuous_apply γ).comp hIndP.continuous)

@[simp, grind =]
theorem piToHomPiEquiv_apply {ι Γ : Type*} [_root_.CommGroup Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] (h : ι → _root_.PontryaginDual Γ) (γ : Γ) (i : ι) :
    piToHomPiEquiv ι Γ h γ i = h i γ := rfl

@[simp, grind =]
theorem piToHomPiEquiv_symm_apply {ι Γ : Type*} [_root_.CommGroup Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] (φ : Γ →ₜ* (ι → Circle)) (i : ι) (γ : Γ) :
    (piToHomPiEquiv ι Γ).symm φ i γ = φ γ i := rfl

/-- Finite cylinder set in the product space `ι → X` determined by a finite set `Λ` of
coordinate-subset pairs `(i, U)`. -/
@[expose]
def cylinderSet {ι X : Type*} (Λ : Finset (ι × Set X)) : Set (ι → X) :=
  {h | ∀ p ∈ Λ, h p.1 ∈ p.2}

/-- Unfolding lemma for `PaperLib.PontryaginDual.cylinderSet`. -/
theorem cylinderSet_def {ι X : Type*} (Λ : Finset (ι × Set X)) :
    cylinderSet Λ = {h | ∀ p ∈ Λ, h p.1 ∈ p.2} := rfl

/-- Membership characterization for `PaperLib.PontryaginDual.cylinderSet`. -/
@[grind =]
theorem mem_cylinderSet_iff {ι X : Type*} (Λ : Finset (ι × Set X)) (h : ι → X) :
    h ∈ cylinderSet Λ ↔ ∀ p ∈ Λ, h p.1 ∈ p.2 := Iff.rfl

/-- Given an indexed open basis `U : Ω → Set X` of `X`, the collection of finite cylinder sets
`{h : ι → X | ∀ p ∈ Λ, h p.1 ∈ U p.2}` indexed by `Λ : Finset (ι × Ω)` forms a topological basis
for the product topology on `ι → X`. -/
theorem isTopologicalBasis_cylinderSet {ι Ω X : Type*} [TopologicalSpace X] {U : Ω → Set X}
    (hU : TopologicalSpace.IsTopologicalBasis (Set.range U)) :
    TopologicalSpace.IsTopologicalBasis
      (Set.range fun Λ : Finset (ι × Ω) ↦ {h : ι → X | ∀ p ∈ Λ, h p.1 ∈ U p.2}) := by
  classical
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨Λ, rfl⟩
    dsimp only
    have hEq : {h : ι → X | ∀ p ∈ Λ, h p.1 ∈ U p.2} =
        ⋂ p ∈ Λ, (fun h : ι → X ↦ h p.1) ⁻¹' U p.2 := by
      ext h
      simp [Set.mem_ofPred_eq]
    rw [hEq]
    refine isOpen_biInter_finset fun p _ ↦ ?_
    exact (hU.isOpen ⟨p.2, rfl⟩).preimage (continuous_apply p.1)
  · intro h V hhV hV_open
    have hV_nhds : V ∈ 𝓝 h := hV_open.mem_nhds hhV
    rw [nhds_pi, Filter.mem_pi] at hV_nhds
    rcases hV_nhds with ⟨I, hI_fin, t, ht_nhds, ht_sub⟩
    have hex : ∀ i ∈ hI_fin.toFinset, ∃ m : Ω, h i ∈ U m ∧ U m ⊆ t i := fun i _ ↦ by
      rcases hU.mem_nhds_iff.mp (ht_nhds i) with ⟨s, ⟨m, rfl⟩, him, hmt⟩
      exact ⟨m, him, hmt⟩
    let Λ : Finset (ι × Ω) :=
      hI_fin.toFinset.attach.image fun i ↦ (i.1, (hex i.1 i.2).choose)
    refine ⟨{g : ι → X | ∀ p ∈ Λ, g p.1 ∈ U p.2}, ⟨Λ, rfl⟩, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨i, hi⟩, _, rfl⟩
      exact (hex i hi).choose_spec.1
    · intro g hg
      refine ht_sub fun i hiI ↦ ?_
      have hiF : i ∈ hI_fin.toFinset := hI_fin.mem_toFinset.mpr hiI
      have hpΛ : (i, (hex i hiF).choose) ∈ Λ :=
        Finset.mem_image.mpr ⟨⟨i, hiF⟩, Finset.mem_attach _ _, rfl⟩
      exact (hex i hiF).choose_spec.2 (hg _ hpΛ)

/-- Given a topological basis `B : Set (Set X)` of `X`, the collection of finite cylinder sets
`cylinderSet Λ` with fiber factors drawn from `B` forms a topological basis for `ι → X`. -/
theorem isTopologicalBasis_cylinderSet_of_isTopologicalBasis {ι X : Type*} [TopologicalSpace X]
    {B : Set (Set X)} (hB : TopologicalSpace.IsTopologicalBasis B) :
    TopologicalSpace.IsTopologicalBasis
      {s : Set (ι → X) |
        ∃ Λ : Finset (ι × Set X), (∀ p ∈ Λ, p.2 ∈ B) ∧ s = cylinderSet Λ} := by
  classical
  let hBase := isTopologicalBasis_cylinderSet (ι := ι) (U := (Subtype.val : B → Set X))
    (by simpa [Subtype.range_coe] using hB)
  convert hBase using 1
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨Λ, hΛ, rfl⟩
    refine ⟨Λ.attach.image fun p ↦ (p.1.1, ⟨p.1.2, hΛ p.1 p.2⟩), ?_⟩
    ext g
    simp only [Set.mem_ofPred_eq, mem_cylinderSet_iff]
    constructor
    · intro hg p hp
      exact hg (p.1, ⟨p.2, hΛ p hp⟩)
        (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
    · intro hg p hp
      rcases Finset.mem_image.mp hp with ⟨⟨q, hq⟩, _, rfl⟩
      exact hg q hq
  · rintro ⟨Λ, rfl⟩
    refine ⟨Λ.image (Prod.map id Subtype.val), ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩
      exact q.2.2
    · ext g
      simp only [Set.mem_ofPred_eq, mem_cylinderSet_iff]
      constructor
      · intro hg p hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        exact hg q hq
      · intro hg q hq
        exact hg (Prod.map id Subtype.val q) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)

end DiscreteDualProduct

end PontryaginDual

/-! ### 3. Algebraic Character Extension and Separation into `Circle` -/

namespace CommGroup

private def unitAddCircleMulEquivCircle : Multiplicative UnitAddCircle ≃* Circle where
  toFun x := Additive.toMul
    (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle (Multiplicative.toAdd x))
  invFun z := Multiplicative.ofAdd
    (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.symm (Additive.ofMul z))
  left_inv x := Multiplicative.toAdd.injective
    (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.symm_apply_apply _)
  right_inv z := Additive.ofMul.injective
    (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.apply_symm_apply _)
  map_mul' x y := by
    change Additive.toMul
      (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle
        (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
    rw [map_add]
    rfl

/-- **Character extension along an injective homomorphism**: because `Circle` is isomorphic to
the divisible group `UnitAddCircle` (`ℝ / ℤ`), every homomorphism `χ : G →* Circle` extends
along any injective homomorphism `f : G →* H` of commutative groups to a homomorphism
`ψ : H →* Circle` satisfying `ψ.comp f = χ`. -/
theorem exists_monoidHom_circle_comp_eq {G H : Type*} [_root_.CommGroup G] [_root_.CommGroup H]
    {f : G →* H} (hf : Function.Injective f) (χ : G →* Circle) :
    ∃ ψ : H →* Circle, ψ.comp f = χ := by
  let fA : Additive G →+ Additive H :=
    { toFun := fun x ↦ Additive.ofMul (f (Additive.toMul x))
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [map_mul] }
  have hfA : Function.Injective fA := fun x y h ↦
    Additive.toMul.injective (hf (Additive.ofMul.injective h))
  let χA : Additive G →+ UnitAddCircle :=
    { toFun := fun x ↦
        Multiplicative.toAdd (unitAddCircleMulEquivCircle.symm (χ (Additive.toMul x)))
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [map_mul] }
  obtain ⟨ψA, hψA⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_comp_eq hfA χA
  let ψ : H →* Circle :=
    { toFun := fun h ↦
        unitAddCircleMulEquivCircle (Multiplicative.ofAdd (ψA (Additive.ofMul h)))
      map_one' := by simp
      map_mul' := fun h₁ h₂ ↦ by simp [map_add, ofAdd_add] }
  refine ⟨ψ, MonoidHom.ext fun g ↦ ?_⟩
  have hg := DFunLike.congr_fun hψA (Additive.ofMul g)
  change ψA (fA (Additive.ofMul g)) = χA (Additive.ofMul g) at hg
  change unitAddCircleMulEquivCircle (Multiplicative.ofAdd (ψA (fA (Additive.ofMul g)))) = χ g
  rw [hg]
  exact unitAddCircleMulEquivCircle.apply_symm_apply (χ g)

/-- **Algebraic character separation from `1`**: for every non-identity element `x` of a
commutative group `G`, there exists a homomorphism `χ : G →* Circle` with `χ x ≠ 1`. -/
theorem exists_monoidHom_circle_apply_ne_one {G : Type*} [_root_.CommGroup G] {x : G}
    (hx : x ≠ 1) :
    ∃ χ : G →* Circle, χ x ≠ 1 := by
  have hxA : (Additive.ofMul x : Additive G) ≠ 0 := fun h ↦ hx (Additive.ofMul.injective h)
  obtain ⟨χA, hχA⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne_zero hxA
  let χ : G →* Circle :=
    { toFun := fun g ↦
        unitAddCircleMulEquivCircle (Multiplicative.ofAdd (χA (Additive.ofMul g)))
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [map_add, ofAdd_add] }
  refine ⟨χ, fun h ↦ hχA ?_⟩
  have h' : unitAddCircleMulEquivCircle (Multiplicative.ofAdd (χA (Additive.ofMul x))) =
      unitAddCircleMulEquivCircle (1 : Multiplicative UnitAddCircle) := by
    simpa [χ] using h
  exact Multiplicative.ofAdd.injective (unitAddCircleMulEquivCircle.injective h')

end CommGroup

/-! ### 4. Concrete Positive and Negative Witnesses -/

namespace PontryaginDual

/-- Positive witness: `PontryaginDual (Circle → Circle)` is nontrivial, witnessed by the coordinate
projection character `circlePiCharacter (Finsupp.single 1 1)`. -/
theorem circlePiCharacter_nontrivial_circle :
    Nontrivial (_root_.PontryaginDual (Circle → Circle)) := by
  refine ⟨⟨circlePiCharacter (Finsupp.single (1 : Circle) (1 : ℤ)), 1, fun h ↦ ?_⟩⟩
  have hv := DFunLike.congr_fun h (fun _ : Circle ↦ (-1 : Circle))
  rw [circlePiCharacter_single, zpow_one, _root_.PontryaginDual.one_apply] at hv
  exact ne_of_apply_ne (fun z : Circle ↦ (z : ℂ)) (by norm_num) hv

/-- Negative witness: for every coordinate `t : Circle`, the projection character
`circlePiCharacter (Finsupp.single t 1)` on `Circle → Circle` is not the trivial character `1`. -/
theorem not_circlePiCharacter_proj_eq_one (t : Circle) :
    ¬ circlePiCharacter (Finsupp.single t (1 : ℤ)) = 1 := by
  intro h
  have hv := DFunLike.congr_fun h (fun _ : Circle ↦ (-1 : Circle))
  rw [circlePiCharacter_single, zpow_one, _root_.PontryaginDual.one_apply] at hv
  exact ne_of_apply_ne (fun z : Circle ↦ (z : ℂ)) (by norm_num) hv

end PontryaginDual

end PaperLib

end
