module

public import PaperLib.RingTheory.Huber.CanonicalReduction.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.Algebra.Nonarchimedean.Completion
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.RingTheory.Huber.Prod

import TauCeti.RingTheory.Huber.Completion.Basic

/-!
# Completion Invariance, Henselian Pairs, and Idempotent Lifting for Canonical Reductions

Building on `PaperLib.RingTheory.Huber.CanonicalReduction.Basic`, this module develops the
completion invariance, Henselian structure, unit reflection, and idempotent lifting theory of
`TauCeti.Huber.CanonicalReduction A`:

1. **Completion invariance**:
   Topological nilpotence is invariant under coercion to `Completion A`
   (`TauCeti.Huber.isTopologicallyNilpotent_completion_coe_iff`), giving an injective homomorphism
   `TauCeti.Huber.CanonicalReduction.toCompletionHom` for any nonarchimedean uniform topological
   commutative ring `A` and an isomorphism `TauCeti.Huber.CanonicalReduction.completionEquiv` for
   any Huber ring `A` (without Hausdorff or Noetherian hypotheses).
2. **Henselian structure of `(A°, A°°)`, unit reflection, and idempotent lifting**:
   Idempotents are power-bounded (`IsIdempotentElem.isPowerBounded`) and separated by
   `CanonicalReduction.mk` when `A` is Hausdorff
   (`TauCeti.Huber.CanonicalReduction.eq_of_isIdempotentElem_of_mk_eq`). Over any complete
   Hausdorff Huber ring `A`, `(A°, A°°)` is Henselian
   (`TauCeti.Huber.instHenselianRingPowerBoundedSubring`), `CanonicalReduction.mk A` reflects units
   (`TauCeti.Huber.isLocalHom_canonicalReductionMk`,
   `TauCeti.Huber.isUnit_canonicalReductionMk_iff`), and idempotents correspond bijectively across
   `A`, `A°`, and `CanonicalReduction A` in all characteristics
   (`TauCeti.Huber.CanonicalReduction.idempotentPowerBoundedEquiv`,
   `TauCeti.Huber.CanonicalReduction.idempotentEquiv`).

## Main declarations

- `TauCeti.Huber.isTopologicallyNilpotent_completion_coe_iff`,
  `TauCeti.Huber.CanonicalReduction.toCompletionHom`,
  `TauCeti.Huber.CanonicalReduction.toCompletionHom_injective`,
  `TauCeti.Huber.CanonicalReduction.toCompletionHom_surjective`,
  `TauCeti.Huber.CanonicalReduction.completionEquiv`: completion invariance of `CanonicalReduction`.
- `IsIdempotentElem.isPowerBounded`, `IsIdempotentElem.mem_powerBoundedSubring`,
  `TauCeti.Huber.idempotentEquivPowerBounded`,
  `TauCeti.Huber.CanonicalReduction.eq_of_isIdempotentElem_of_mk_eq`: power-boundedness and
  Hausdorff uniqueness of idempotents.
- `TauCeti.Huber.topologicallyNilpotentIdeal_le_jacobson`,
  `TauCeti.Huber.instHenselianRingPowerBoundedSubring`,
  `TauCeti.Huber.isLocalHom_canonicalReductionMk`,
  `TauCeti.Huber.isUnit_canonicalReductionMk_iff`,
  `TauCeti.Huber.exists_isRoot_and_canonicalReductionMk_eq`,
  `TauCeti.Huber.existsUnique_isIdempotentElem_canonicalReductionMk_eq`,
  `TauCeti.Huber.CanonicalReduction.idempotentPowerBoundedEquiv`,
  `TauCeti.Huber.CanonicalReduction.idempotentEquiv`: Henselianity of `(A°, A°°)`, unit reflection,
  and characteristic-free idempotent equivalences.
- `TauCeti.Huber.not_isReduced_and_nontrivial_canonicalReduction_zmod_twelve`,
  `TauCeti.Huber.nontrivial_idempotent_lift_padic_prod`: concrete non-vacuity witnesses.
-/

public section

open Filter Polynomial Topology UniformSpace

namespace TauCeti.Huber

/-! ### Completion invariance of topological nilpotence and canonical reduction -/

section CompletionElement

variable {A : Type*} [Ring A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]

/-- An element of a uniform topological ring has topologically nilpotent image in the separated
completion `Completion A` if and only if it is topologically nilpotent in `A`. -/
@[simp]
theorem isTopologicallyNilpotent_completion_coe_iff {a : A} :
    IsTopologicallyNilpotent (a : Completion A) ↔ IsTopologicallyNilpotent a := by
  have hcoe (n : ℕ) : ((a ^ n : A) : Completion A) = (a : Completion A) ^ n :=
    map_pow (Completion.coeRingHom : A →+* Completion A) a n
  rw [IsTopologicallyNilpotent, IsTopologicallyNilpotent,
    (Completion.isDenseInducing_coe (α := A)).isInducing.tendsto_nhds_iff]
  simp only [Function.comp_def, hcoe, Completion.coe_zero]

/-- Coercion to `Completion A` preserves topological nilpotence. -/
theorem isTopologicallyNilpotent_completion_coe_of_isTopologicallyNilpotent {a : A}
    (ha : IsTopologicallyNilpotent a) : IsTopologicallyNilpotent (a : Completion A) :=
  isTopologicallyNilpotent_completion_coe_iff.mpr ha

/-- An element whose image in `Completion A` is topologically nilpotent was already topologically
nilpotent in `A`. -/
theorem isTopologicallyNilpotent_of_isTopologicallyNilpotent_completion_coe {a : A}
    (ha : IsTopologicallyNilpotent (a : Completion A)) : IsTopologicallyNilpotent a :=
  isTopologicallyNilpotent_completion_coe_iff.mp ha

end CompletionElement

namespace CanonicalReduction

section CompletionNonarchimedean

variable (A : Type*) [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [NonarchimedeanAddGroup A]

/-- The canonical ring homomorphism `CanonicalReduction A →+* CanonicalReduction (Completion A)`
induced by the uniform completion map `A →+* Completion A`. -/
noncomputable def toCompletionHom :
    CanonicalReduction A →+* CanonicalReduction (Completion A) :=
  map (Completion.coeRingHom : A →+* Completion A) (Completion.continuous_coe A)
    fun _ ↦ isPowerBounded_completion_coe_of_isPowerBounded

/-- Unfolding equation for `CanonicalReduction.toCompletionHom`. -/
theorem toCompletionHom_def :
    toCompletionHom A =
      map (Completion.coeRingHom : A →+* Completion A) (Completion.continuous_coe A)
        (fun _ ↦ isPowerBounded_completion_coe_of_isPowerBounded) := (rfl)

/-- Action of `CanonicalReduction.toCompletionHom A` on residue classes `mk A x` (`x : A°`). -/
@[simp]
theorem toCompletionHom_mk (x : powerBoundedSubring A) :
    toCompletionHom A (mk A x) =
      mk (Completion A)
        ⟨((x : A) : Completion A),
          mem_powerBoundedSubring.mpr (isPowerBounded_completion_coe_of_isPowerBounded
            (mem_powerBoundedSubring.mp x.2))⟩ :=
  (map_mk _ _ _ x).trans
    (congrArg (mk (Completion A)) (Subtype.ext (RingHom.coe_restrictPowerBounded _ _ x)))

/-- For any nonarchimedean uniform topological commutative ring `A`, the induced map
`CanonicalReduction A →+* CanonicalReduction (Completion A)` is injective. -/
theorem toCompletionHom_injective : Function.Injective (toCompletionHom A) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨x, rfl⟩ := mk_surjective A z
  rw [toCompletionHom_mk, mk_eq_zero_iff, isTopologicallyNilpotent_completion_coe_iff,
    ← mk_eq_zero_iff] at hz
  exact hz

end CompletionNonarchimedean

section CompletionHuber

variable (A : Type*) [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsHuberRing A]

/-- For any Huber ring `A` (not necessarily Hausdorff or Noetherian), the canonical map
`CanonicalReduction A →+* CanonicalReduction (Completion A)` is surjective because `A°` has dense
image in `(Completion A)°` and `(Completion A)°°` is open. -/
theorem toCompletionHom_surjective : Function.Surjective (toCompletionHom A) := by
  intro z
  obtain ⟨y, rfl⟩ := mk_surjective (Completion A) z
  have hy : (y : Completion A) ∈
      ((powerBoundedSubring A).map
        (Completion.coeRingHom : A →+* Completion A)).topologicalClosure := by
    rw [topologicalClosure_map_coeRingHom_powerBoundedSubring]
    exact y.2
  rw [Completion.mem_topologicalClosure_map_coeRingHom_iff] at hy
  have hopen : IsOpen ((fun w : Completion A ↦ w - (y : Completion A)) ⁻¹'
      {u : Completion A | IsTopologicallyNilpotent u}) :=
    isOpen_setOf_isTopologicallyNilpotent.preimage (continuous_sub_right _)
  have hy0 : (y : Completion A) ∈ (fun w : Completion A ↦ w - (y : Completion A)) ⁻¹'
      {u : Completion A | IsTopologicallyNilpotent u} := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sub_self, IsTopologicallyNilpotent.zero]
  obtain ⟨_, hw, a, ha, rfl⟩ := mem_closure_iff.mp hy _ hopen hy0
  refine ⟨mk A ⟨a, ha⟩, ?_⟩
  rw [toCompletionHom_mk, mk_eq_mk_iff]
  exact hw

/-- For any Huber ring `A`, `toCompletionHom A` is bijective. -/
theorem toCompletionHom_bijective : Function.Bijective (toCompletionHom A) :=
  ⟨toCompletionHom_injective A, toCompletionHom_surjective A⟩

/-- Completion invariance of canonical reduction: for any Huber ring `A` (without Hausdorff or
Noetherian assumptions), passing to the separated completion `Completion A` induces a canonical
ring isomorphism `CanonicalReduction A ≃+* CanonicalReduction (Completion A)`. -/
noncomputable def completionEquiv :
    CanonicalReduction A ≃+* CanonicalReduction (Completion A) :=
  RingEquiv.ofBijective (toCompletionHom A) (toCompletionHom_bijective A)

/-- Coercing `CanonicalReduction.completionEquiv A` to a ring homomorphism yields
`toCompletionHom A`. -/
theorem coe_completionEquiv :
    (completionEquiv A : CanonicalReduction A →+* CanonicalReduction (Completion A)) =
      toCompletionHom A := (rfl)

/-- Action of `CanonicalReduction.completionEquiv A` on a residue class `mk A x` (`x : A°`). -/
@[simp]
theorem completionEquiv_mk (x : powerBoundedSubring A) :
    completionEquiv A (mk A x) =
      mk (Completion A)
        ⟨((x : A) : Completion A),
          mem_powerBoundedSubring.mpr (isPowerBounded_completion_coe_of_isPowerBounded
            (mem_powerBoundedSubring.mp x.2))⟩ :=
  toCompletionHom_mk A x

/-- Action of `(CanonicalReduction.completionEquiv A).symm` on the residue class of the completion
coercion of `x : A°`. -/
@[simp]
theorem completionEquiv_symm_mk_coe (x : powerBoundedSubring A)
    (hx : ((x : A) : Completion A) ∈ powerBoundedSubring (Completion A)) :
    (completionEquiv A).symm (mk (Completion A) ⟨((x : A) : Completion A), hx⟩) = mk A x := by
  apply (completionEquiv A).injective
  rw [RingEquiv.apply_symm_apply, completionEquiv_mk]

end CompletionHuber

end CanonicalReduction

end TauCeti.Huber

/-! ### Power-boundedness and Hausdorff separation of idempotents -/

section IdempotentPowerBounded

open TauCeti.Huber

/-- Every idempotent element `e` (`e * e = e`) of a topological monoid with zero and separately
continuous multiplication is power-bounded, since its powers lie in the finite set `{1, e}`. -/
theorem IsIdempotentElem.isPowerBounded {M : Type*} [MonoidWithZero M] [TopologicalSpace M]
    [SeparatelyContinuousMul M] {e : M} (he : IsIdempotentElem e) : IsPowerBounded e := by
  refine isPowerBounded_iff.mpr ((isBounded_finite (S := ({1, e} : Set M)) (by simp)).subset ?_)
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => simp
  | succ n => simp [he.pow_succ_eq]

end IdempotentPowerBounded

namespace TauCeti.Huber

section IdempotentGeneral

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanAddGroup A]

/-- In a nonarchimedean commutative ring with separately continuous multiplication, every
idempotent element belongs to the power-bounded subring `A°`. -/
theorem _root_.IsIdempotentElem.mem_powerBoundedSubring [SeparatelyContinuousMul A] {e : A}
    (he : IsIdempotentElem e) : e ∈ powerBoundedSubring A :=
  TauCeti.Huber.mem_powerBoundedSubring.mpr he.isPowerBounded

variable (A) in
/-- Bijection between idempotents of `A` and idempotents of `A°` in any nonarchimedean commutative
ring with separately continuous multiplication. -/
def idempotentEquivPowerBounded [SeparatelyContinuousMul A] :
    {e : A // IsIdempotentElem e} ≃ {e : powerBoundedSubring A // IsIdempotentElem e} where
  toFun e := ⟨⟨e.1, TauCeti.Huber.mem_powerBoundedSubring.mpr e.2.isPowerBounded⟩,
    by
      rw [IsIdempotentElem]
      exact Subtype.ext e.2.eq⟩
  invFun e := ⟨(e.1 : A), congrArg Subtype.val e.2.eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The underlying element of `idempotentEquivPowerBounded A e` in `A` is `e.1`. -/
@[simp]
theorem coe_idempotentEquivPowerBounded_apply [SeparatelyContinuousMul A]
    (e : {e : A // IsIdempotentElem e}) :
    (((idempotentEquivPowerBounded A e).1 : powerBoundedSubring A) : A) = e.1 := (rfl)

/-- The inverse `(idempotentEquivPowerBounded A).symm` coerces an idempotent of `A°` into `A`. -/
@[simp]
theorem coe_idempotentEquivPowerBounded_symm_apply [SeparatelyContinuousMul A]
    (e : {e : powerBoundedSubring A // IsIdempotentElem e}) :
    ((idempotentEquivPowerBounded A).symm e).1 = (e.1 : A) := (rfl)

/-- In a Hausdorff nonarchimedean commutative ring with continuous multiplication, two idempotents
of `A°` with the same image in `CanonicalReduction A` are equal: their difference `d` satisfies
`d ^ (2 * k + 1) = d` for all `k` while `d ^ n → 0`. -/
theorem CanonicalReduction.eq_of_isIdempotentElem_of_mk_eq [ContinuousMul A] [T2Space A]
    {e₁ e₂ : powerBoundedSubring A} (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (hmk : CanonicalReduction.mk A e₁ = CanonicalReduction.mk A e₂) :
    e₁ = e₂ := by
  have h1 : (e₁ : A) * (e₁ : A) = (e₁ : A) := congrArg Subtype.val he₁.eq
  have h2 : (e₂ : A) * (e₂ : A) = (e₂ : A) := congrArg Subtype.val he₂.eq
  have hd3 : ((e₁ : A) - (e₂ : A)) ^ 3 = (e₁ : A) - (e₂ : A) := by
    calc ((e₁ : A) - (e₂ : A)) ^ 3
        = ((e₁ : A) * (e₁ : A)) * (e₁ : A) - 3 * ((e₁ : A) * (e₁ : A)) * (e₂ : A) +
            3 * (e₁ : A) * ((e₂ : A) * (e₂ : A)) - ((e₂ : A) * (e₂ : A)) * (e₂ : A) := by ring
      _ = (e₁ : A) - (e₂ : A) := by rw [h1, h2, h1, h2]; ring
  have hpow (k : ℕ) : ((e₁ : A) - (e₂ : A)) ^ (2 * k + 1) = (e₁ : A) - (e₂ : A) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc ((e₁ : A) - (e₂ : A)) ^ (2 * (k + 1) + 1)
          = ((e₁ : A) - (e₂ : A)) ^ (2 * k + 1) * ((e₁ : A) - (e₂ : A)) ^ 2 := by ring
        _ = ((e₁ : A) - (e₂ : A)) ^ 3 := by rw [ih]; ring
        _ = (e₁ : A) - (e₂ : A) := hd3
  have hdnil : IsTopologicallyNilpotent ((e₁ : A) - (e₂ : A)) :=
    CanonicalReduction.mk_eq_mk_iff.mp hmk
  have htend : Tendsto (fun k : ℕ ↦ ((e₁ : A) - (e₂ : A)) ^ (2 * k + 1)) atTop (𝓝 (0 : A)) :=
    hdnil.comp (tendsto_atTop_mono (f := id) (g := fun k : ℕ ↦ 2 * k + 1)
      (fun k ↦ by dsimp; omega) tendsto_id)
  simp only [hpow] at htend
  exact Subtype.ext (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds htend))

end IdempotentGeneral

/-! ### Henselian structure of `(A°, A°°)`, unit reflection, and idempotent lifting -/

section EnlargeIdealHelper

/-- Elements already belonging to an ideal of definition remain in the enlarged ideal of definition
produced by `PairOfDefinition.enlargeIdeal`. -/
private theorem mem_enlargeIdeal_idealOfDefinition_of_mem {A : Type*} [CommRing A]
    [TopologicalSpace A] (R : PairOfDefinition A) {y x : R.ringOfDefinition}
    (hy : IsTopologicallyNilpotent y) (hx : x ∈ R.idealOfDefinition)
    (hx' : (x : A) ∈ (R.enlargeIdeal hy).ringOfDefinition) :
    (⟨(x : A), hx'⟩ : (R.enlargeIdeal hy).ringOfDefinition) ∈
      (R.enlargeIdeal hy).idealOfDefinition := by
  rw [R.enlargeIdeal_idealOfDefinition hy]
  generalize (R.enlargeIdeal hy).ringOfDefinition = B, R.enlargeIdeal_ringOfDefinition hy = hEq
    at hx' ⊢
  cases hEq
  exact Ideal.mem_sup_left hx

end EnlargeIdealHelper

section HenselianAndIdempotents

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsHuberRing A] [CompleteSpace A] [T0Space A]

/-- In a complete Hausdorff Huber ring `A`, the ideal `A°°` of topologically nilpotent elements is
contained in the Jacobson radical of the power-bounded subring `A°`. -/
theorem topologicallyNilpotentIdeal_le_jacobson :
    topologicallyNilpotentIdeal A ≤ Ring.jacobson (powerBoundedSubring A) := by
  classical
  intro z hz
  rw [Ring.mem_jacobson_iff]
  intro y
  obtain ⟨P, hPB, hs⟩ := exists_pairOfDefinition_finset_subset (isOpen_powerBoundedSubring A)
    {z, y} (fun x _ ↦ mem_powerBoundedSubring.mp x.property)
  let z₀ : P.ringOfDefinition := ⟨(z : A), hs z (by simp)⟩
  have hznil : IsTopologicallyNilpotent z₀ :=
    isTopologicallyNilpotent_mk (hs z (by simp)) (mem_topologicallyNilpotentIdeal.mp hz)
  let Q := P.enlargeIdeal hznil
  have hQB : Q.ringOfDefinition ≤ powerBoundedSubring A :=
    (P.enlargeIdeal_ringOfDefinition hznil).symm ▸ hPB
  have hzQ_mem : (z : A) ∈ Q.ringOfDefinition :=
    (P.enlargeIdeal_ringOfDefinition hznil).symm ▸ hs z (by simp)
  have hyQ_mem : (y : A) ∈ Q.ringOfDefinition :=
    (P.enlargeIdeal_ringOfDefinition hznil).symm ▸ hs y (by simp)
  have hzI : (⟨(z : A), hzQ_mem⟩ : Q.ringOfDefinition) ∈ Q.idealOfDefinition :=
    P.mem_enlargeIdeal_idealOfDefinition hznil hzQ_mem
  have hzjac : (⟨(z : A), hzQ_mem⟩ : Q.ringOfDefinition) ∈ Ring.jacobson Q.ringOfDefinition :=
    HenselianRing.jac hzI
  exact (Ring.mem_jacobson_iff.mp hzjac ⟨(y : A), hyQ_mem⟩).map (Subring.inclusion hQB)

/-- For any complete Hausdorff Huber ring `A`, the pair `(A°, A°°)` is a Henselian pair, even when
`A°` is neither Noetherian nor adically separated. -/
instance instHenselianRingPowerBoundedSubring :
    HenselianRing (powerBoundedSubring A) (topologicallyNilpotentIdeal A) := by
  classical
  refine ⟨topologicallyNilpotentIdeal_le_jacobson, fun f hf a₀ hfa₀ hu ↦ ?_⟩
  obtain ⟨bbar, hbbar⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective bbar
  let z₁ : powerBoundedSubring A := f.eval a₀
  let z₂ : powerBoundedSubring A := f.derivative.eval a₀ * b₀ - 1
  have hz₂ : z₂ ∈ topologicallyNilpotentIdeal A := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [z₂] using sub_eq_zero.mpr hbbar
  let s : Finset (powerBoundedSubring A) := {a₀, b₀, z₁, z₂} ∪ f.coeffs
  obtain ⟨P, hPB, hs⟩ := exists_pairOfDefinition_finset_subset (isOpen_powerBoundedSubring A) s
    (fun x _ ↦ mem_powerBoundedSubring.mp x.property)
  have hz₁P : (z₁ : A) ∈ P.ringOfDefinition := hs z₁ (by simp [s])
  have hy₁ : IsTopologicallyNilpotent (⟨(z₁ : A), hz₁P⟩ : P.ringOfDefinition) :=
    isTopologicallyNilpotent_mk hz₁P (mem_topologicallyNilpotentIdeal.mp hfa₀)
  let P₁ := P.enlargeIdeal hy₁
  have hz₂P₁ : (z₂ : A) ∈ P₁.ringOfDefinition :=
    (P.enlargeIdeal_ringOfDefinition hy₁).symm ▸ hs z₂ (by simp [s])
  have hy₂ : IsTopologicallyNilpotent (⟨(z₂ : A), hz₂P₁⟩ : P₁.ringOfDefinition) :=
    isTopologicallyNilpotent_mk hz₂P₁ (mem_topologicallyNilpotentIdeal.mp hz₂)
  let Q := P₁.enlargeIdeal hy₂
  have hQP : Q.ringOfDefinition = P.ringOfDefinition := by
    rw [P₁.enlargeIdeal_ringOfDefinition hy₂, P.enlargeIdeal_ringOfDefinition hy₁]
  have hQB : Q.ringOfDefinition ≤ powerBoundedSubring A := hQP ▸ hPB
  let ι : Q.ringOfDefinition →+* powerBoundedSubring A := Subring.inclusion hQB
  have hinj : Function.Injective ι := Subring.inclusion_injective hQB
  have hmemQ (x : powerBoundedSubring A) (hx : x ∈ s) : (x : A) ∈ Q.ringOfDefinition :=
    hQP ▸ hs x hx
  have hlift : f ∈ Polynomial.lifts ι := by
    rw [lifts_iff_coeffs_subset_range]
    exact fun x hx ↦ ⟨⟨(x : A), hmemQ x (Finset.mem_union_right _ hx)⟩, rfl⟩
  obtain ⟨g, hg, -, hgmonic⟩ := lifts_and_natDegree_eq_and_monic hlift hf
  let a₀' : Q.ringOfDefinition := ⟨(a₀ : A), hmemQ a₀ (by simp [s])⟩
  let b₀' : Q.ringOfDefinition := ⟨(b₀ : A), hmemQ b₀ (by simp [s])⟩
  let z₁' : Q.ringOfDefinition := ⟨(z₁ : A), hmemQ z₁ (by simp [s])⟩
  let z₂' : Q.ringOfDefinition := ⟨(z₂ : A), hmemQ z₂ (by simp [s])⟩
  have hz₁P₁_mem : (z₁ : A) ∈ P₁.ringOfDefinition :=
    (P.enlargeIdeal_ringOfDefinition hy₁).symm ▸ hz₁P
  have hz₁Q : z₁' ∈ Q.idealOfDefinition :=
    mem_enlargeIdeal_idealOfDefinition_of_mem P₁ hy₂
      (P.mem_enlargeIdeal_idealOfDefinition hy₁ hz₁P₁_mem) (hmemQ z₁ (by simp [s]))
  have hz₂Q : z₂' ∈ Q.idealOfDefinition :=
    P₁.mem_enlargeIdeal_idealOfDefinition hy₂ (hmemQ z₂ (by simp [s]))
  have hga₀' : g.eval a₀' = z₁' := by
    apply hinj; rw [← eval_map_apply, hg]; rfl
  have hgderiv : g.derivative.eval a₀' * b₀' - 1 = z₂' := by
    apply hinj; rw [map_sub, map_mul, map_one, ← eval_map_apply, ← derivative_map, hg]; rfl
  have hunitQ : IsUnit (Ideal.Quotient.mk Q.idealOfDefinition (g.derivative.eval a₀')) := by
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk Q.idealOfDefinition b₀', ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk Q.idealOfDefinition), Ideal.Quotient.eq, hgderiv]
    exact hz₂Q
  obtain ⟨x', hx', hxa'⟩ :=
    HenselianRing.is_henselian g hgmonic a₀' (hga₀' ▸ hz₁Q) hunitQ
  refine ⟨ι x', by simpa only [hg] using hx'.map ι, ?_⟩
  rw [mem_topologicallyNilpotentIdeal]
  exact Q.isTopologicallyNilpotent_of_mem_idealOfDefinition hxa'

/-- Over a complete Hausdorff Huber ring `A`, the canonical reduction projection
`CanonicalReduction.mk A : A° →+* CanonicalReduction A` is a local ring homomorphism. -/
instance isLocalHom_canonicalReductionMk : IsLocalHom (CanonicalReduction.mk A) := by
  rw [CanonicalReduction.mk_def]
  exact isLocalHom_of_le_jacobson topologicallyNilpotentIdeal_le_jacobson

/-- Unit reflection along `CanonicalReduction.mk A`: an element `x ∈ A°` of a complete Hausdorff
Huber ring is a unit in `A°` if and only if its residue class in `CanonicalReduction A` is a
unit. (Also fired automatically by `simp` via `isUnit_map_iff` and
`isLocalHom_canonicalReductionMk`.) -/
theorem isUnit_canonicalReductionMk_iff {x : powerBoundedSubring A} :
    IsUnit (CanonicalReduction.mk A x) ↔ IsUnit x :=
  isUnit_map_iff (CanonicalReduction.mk A) x

/-- Simple-root Hensel lifting for `(A°, A°°)` phrased directly in terms of
`CanonicalReduction.mk A`: if `f ∈ A°[X]` is monic, `f(a₀) ∈ A°°`, and `f'(a₀)` maps to a unit in
`CanonicalReduction A`, then there exists `a ∈ A°` with `f(a) = 0` and `mk A a = mk A a₀`. -/
theorem exists_isRoot_and_canonicalReductionMk_eq {f : Polynomial (powerBoundedSubring A)}
    (hf : f.Monic) {a₀ : powerBoundedSubring A}
    (hfa₀ : CanonicalReduction.mk A (f.eval a₀) = 0)
    (hderiv : IsUnit (CanonicalReduction.mk A (f.derivative.eval a₀))) :
    ∃ a : powerBoundedSubring A, f.IsRoot a ∧
      CanonicalReduction.mk A a = CanonicalReduction.mk A a₀ := by
  have hmem : f.eval a₀ ∈ topologicallyNilpotentIdeal A :=
    CanonicalReduction.mk_eq_zero_iff_mem.mp hfa₀
  have hu : IsUnit (Ideal.Quotient.mk (topologicallyNilpotentIdeal A) (f.derivative.eval a₀)) := by
    rwa [← CanonicalReduction.mk_def]
  obtain ⟨a, ha, hdiff⟩ := HenselianRing.is_henselian f hf a₀ hmem hu
  exact ⟨a, ha, CanonicalReduction.mk_eq_mk_iff_mem.mpr hdiff⟩

/-- Characteristic-free unique idempotent lifting for complete Hausdorff Huber rings: every
idempotent `ē` of `CanonicalReduction A` lifts to a unique idempotent `e` of `A°`. -/
theorem existsUnique_isIdempotentElem_canonicalReductionMk_eq {ē : CanonicalReduction A}
    (hē : IsIdempotentElem ē) :
    ∃! e : powerBoundedSubring A, IsIdempotentElem e ∧ CanonicalReduction.mk A e = ē := by
  obtain ⟨a₀, rfl⟩ := CanonicalReduction.mk_surjective A ē
  let f : Polynomial (powerBoundedSubring A) := X ^ 2 - X
  have hf_monic : f.Monic := by
    rcases subsingleton_or_nontrivial (powerBoundedSubring A) with hsub | hnontriv
    · exact Subsingleton.elim _ _
    · refine Monic.sub_of_left (monic_X_pow 2) ?_
      rw [degree_X, degree_X_pow]
      exact Nat.cast_lt.mpr (by decide)
  have hfa₀ : CanonicalReduction.mk A (f.eval a₀) = 0 := by
    have hev : f.eval a₀ = a₀ * a₀ - a₀ := by simp [f, sq]
    rw [hev, map_sub, map_mul, hē.eq, sub_self]
  have hderiv : IsUnit (CanonicalReduction.mk A (f.derivative.eval a₀)) := by
    have hfd : f.derivative.eval a₀ = 2 * a₀ - 1 := by
      simp only [f, sq, derivative_sub, derivative_mul, derivative_X, mul_one, one_mul,
        eval_sub, eval_add, eval_X, eval_one]
      ring
    rw [hfd, map_sub, map_mul, map_ofNat, map_one]
    set u : CanonicalReduction A := 2 * CanonicalReduction.mk A a₀ - 1
    refine isUnit_iff_exists_inv.mpr ⟨u, ?_⟩
    have hē2 : CanonicalReduction.mk A a₀ * CanonicalReduction.mk A a₀ =
        CanonicalReduction.mk A a₀ := hē.eq
    calc u * u
        = 4 * (CanonicalReduction.mk A a₀ * CanonicalReduction.mk A a₀ -
            CanonicalReduction.mk A a₀) + 1 := by ring
      _ = 1 := by rw [hē2, sub_self, mul_zero, zero_add]
  obtain ⟨e, he_root, he_mk⟩ := exists_isRoot_and_canonicalReductionMk_eq hf_monic hfa₀ hderiv
  have he_idem : IsIdempotentElem e := by
    rw [IsIdempotentElem, ← sq, ← sub_eq_zero]
    simpa [f, IsRoot.def] using he_root
  refine ⟨e, ⟨he_idem, he_mk⟩, fun e' ⟨he'_idem, he'_mk⟩ ↦ ?_⟩
  exact CanonicalReduction.eq_of_isIdempotentElem_of_mk_eq he'_idem he_idem
    (he'_mk.trans he_mk.symm)

variable (A) in
/-- Equivalence between idempotents of `A°` and idempotents of `CanonicalReduction A` for a
complete Hausdorff Huber ring `A`, valid in arbitrary characteristic. -/
noncomputable def CanonicalReduction.idempotentPowerBoundedEquiv :
    {e : powerBoundedSubring A // IsIdempotentElem e} ≃
      {ē : CanonicalReduction A // IsIdempotentElem ē} :=
  Equiv.ofBijective
    (fun e ↦ ⟨CanonicalReduction.mk A e.1, e.2.map (CanonicalReduction.mk A)⟩)
    ⟨fun e₁ e₂ h ↦ Subtype.ext <|
      CanonicalReduction.eq_of_isIdempotentElem_of_mk_eq e₁.2 e₂.2 (congrArg Subtype.val h),
      fun ē ↦ by
        obtain ⟨e, ⟨he_idem, he_mk⟩, -⟩ :=
          existsUnique_isIdempotentElem_canonicalReductionMk_eq ē.2
        exact ⟨⟨e, he_idem⟩, Subtype.ext he_mk⟩⟩

/-- The forward map `CanonicalReduction.idempotentPowerBoundedEquiv A` sends an idempotent of `A°`
to its residue class in `CanonicalReduction A`. -/
@[simp]
theorem CanonicalReduction.coe_idempotentPowerBoundedEquiv_apply
    (e : {e : powerBoundedSubring A // IsIdempotentElem e}) :
    ((CanonicalReduction.idempotentPowerBoundedEquiv A e).1 : CanonicalReduction A) =
      CanonicalReduction.mk A e.1 := (rfl)

/-- Reducing the lifted idempotent `(CanonicalReduction.idempotentPowerBoundedEquiv A).symm ē`
modulo `A°°` recovers `ē`. -/
@[simp]
theorem CanonicalReduction.mk_idempotentPowerBoundedEquiv_symm_apply
    (ē : {ē : CanonicalReduction A // IsIdempotentElem ē}) :
    CanonicalReduction.mk A ((CanonicalReduction.idempotentPowerBoundedEquiv A).symm ē).1 = ē.1 :=
  congrArg Subtype.val ((CanonicalReduction.idempotentPowerBoundedEquiv A).apply_symm_apply ē)

variable (A) in
/-- Equivalence between idempotents of a complete Hausdorff Huber ring `A` and idempotents of its
canonical reduction `CanonicalReduction A`, valid in arbitrary characteristic. -/
noncomputable def CanonicalReduction.idempotentEquiv :
    {e : A // IsIdempotentElem e} ≃ {ē : CanonicalReduction A // IsIdempotentElem ē} :=
  (idempotentEquivPowerBounded A).trans (CanonicalReduction.idempotentPowerBoundedEquiv A)

/-- Unfolding equation for `CanonicalReduction.idempotentEquiv`. -/
theorem CanonicalReduction.idempotentEquiv_def :
    CanonicalReduction.idempotentEquiv A =
      (idempotentEquivPowerBounded A).trans (CanonicalReduction.idempotentPowerBoundedEquiv A) :=
  (rfl)

/-- The forward map `CanonicalReduction.idempotentEquiv A` sends an idempotent `e` of `A` to the
residue class of `e` in `CanonicalReduction A`. -/
@[simp]
theorem CanonicalReduction.coe_idempotentEquiv_apply (e : {e : A // IsIdempotentElem e}) :
    ((CanonicalReduction.idempotentEquiv A e).1 : CanonicalReduction A) =
      CanonicalReduction.mk A ⟨e.1, mem_powerBoundedSubring.mpr e.2.isPowerBounded⟩ := (rfl)

/-- Reducing the lifted idempotent `(CanonicalReduction.idempotentEquiv A).symm ē` modulo `A°°`
recovers `ē`. -/
@[simp]
theorem CanonicalReduction.mk_idempotentEquiv_symm_apply
    (ē : {ē : CanonicalReduction A // IsIdempotentElem ē}) :
    CanonicalReduction.mk A
        ⟨((CanonicalReduction.idempotentEquiv A).symm ē).1,
          mem_powerBoundedSubring.mpr
            ((CanonicalReduction.idempotentEquiv A).symm ē).2.isPowerBounded⟩ =
      ē.1 :=
  CanonicalReduction.mk_idempotentPowerBoundedEquiv_symm_apply ē

end HenselianAndIdempotents

/-! ### Concrete non-vacuity witnesses -/

section NonVacuityWitnesses

/-- `ZMod 12` with the discrete topology is a non-reduced Huber ring (`(6 : ZMod 12) ≠ 0` and
`6 ^ 2 = 0`) whose canonical reduction `CanonicalReduction (ZMod 12)` is both nontrivial and
reduced, with `6` killed in `CanonicalReduction (ZMod 12)`. -/
theorem not_isReduced_and_nontrivial_canonicalReduction_zmod_twelve :
    ¬ IsReduced (ZMod 12) ∧ Nontrivial (CanonicalReduction (ZMod 12)) ∧
      IsReduced (CanonicalReduction (ZMod 12)) ∧
      CanonicalReduction.mk (ZMod 12)
        ⟨(6 : ZMod 12),
          mem_powerBoundedSubring.mpr (isPowerBounded_of_isLinearTopology 6)⟩ = 0 := by
  refine ⟨?_, ?_, inferInstance, ?_⟩
  · intro hred
    have h6 : (6 : ZMod 12) = 0 := hred.eq_zero (6 : ZMod 12) ⟨2, by decide⟩
    exact (by decide : (6 : ZMod 12) ≠ 0) h6
  · refine ⟨0, 1, fun h01 ↦ ?_⟩
    have hnil : IsTopologicallyNilpotent (1 : ZMod 12) := by
      have hmk : CanonicalReduction.mk (ZMod 12) 1 = 0 :=
        (map_one (CanonicalReduction.mk (ZMod 12))).trans h01.symm
      simpa using CanonicalReduction.mk_eq_zero_iff.mp hmk
    obtain ⟨n, hn⟩ := hnil.exists_pow_mem_of_mem_nhds
      ((isOpen_discrete ({0} : Set (ZMod 12))).mem_nhds rfl)
    simp only [one_pow, Set.mem_singleton_iff] at hn
    exact (by decide : (1 : ZMod 12) ≠ 0) hn
  · rw [CanonicalReduction.mk_eq_zero_iff]
    refine tendsto_atTop_nhds.mpr fun U hU _ ↦ ⟨2, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hpow : (6 : ZMod 12) ^ (2 + k) = 0 := by
      rw [pow_add, show (6 : ZMod 12) ^ 2 = 0 by decide, zero_mul]
    rwa [hpow]

/-- On the complete Hausdorff Tate product `ℚ_[2] × ℚ_[3]`, the power-bounded element
`a₀ = ((3 : ℚ_[2]), (3 : ℚ_[3]))` is not idempotent, its image `ē` in
`CanonicalReduction (ℚ_[2] × ℚ_[3])` is a nontrivial idempotent (`ē ≠ 0`, `ē ≠ 1`), and its unique
Henselian idempotent lift via `CanonicalReduction.idempotentEquiv` is
`((1 : ℚ_[2]), (0 : ℚ_[3]))`. -/
theorem nontrivial_idempotent_lift_padic_prod :
    ∃ (a₀ : powerBoundedSubring (ℚ_[2] × ℚ_[3]))
      (hē : IsIdempotentElem (CanonicalReduction.mk (ℚ_[2] × ℚ_[3]) a₀)),
      ¬ IsIdempotentElem a₀ ∧
        CanonicalReduction.mk (ℚ_[2] × ℚ_[3]) a₀ ≠ 0 ∧
        CanonicalReduction.mk (ℚ_[2] × ℚ_[3]) a₀ ≠ 1 ∧
        ((CanonicalReduction.idempotentEquiv (ℚ_[2] × ℚ_[3])).symm
          ⟨CanonicalReduction.mk (ℚ_[2] × ℚ_[3]) a₀, hē⟩).1 = ((1 : ℚ_[2]), (0 : ℚ_[3])) := by
  have ha₀_mem : ((3 : ℚ_[2]), (3 : ℚ_[3])) ∈ powerBoundedSubring (ℚ_[2] × ℚ_[3]) := by
    rw [powerBoundedSubring_prod, Subring.mem_prod]
    exact ⟨natCast_mem (powerBoundedSubring ℚ_[2]) 3,
      natCast_mem (powerBoundedSubring ℚ_[3]) 3⟩
  let a₀ : powerBoundedSubring (ℚ_[2] × ℚ_[3]) := ⟨((3 : ℚ_[2]), (3 : ℚ_[3])), ha₀_mem⟩
  have he₁_idem : IsIdempotentElem ((1 : ℚ_[2]), (0 : ℚ_[3])) := by
    rw [IsIdempotentElem]
    ext <;> simp
  let e₁ : powerBoundedSubring (ℚ_[2] × ℚ_[3]) :=
    ⟨((1 : ℚ_[2]), (0 : ℚ_[3])), mem_powerBoundedSubring.mpr he₁_idem.isPowerBounded⟩
  have hmk_eq : CanonicalReduction.mk (ℚ_[2] × ℚ_[3]) a₀ =
      CanonicalReduction.mk (ℚ_[2] × ℚ_[3]) e₁ := by
    rw [CanonicalReduction.mk_eq_mk_iff]
    have hsub : ((a₀ : ℚ_[2] × ℚ_[3]) - (e₁ : ℚ_[2] × ℚ_[3])) = ((2 : ℚ_[2]), (3 : ℚ_[3])) := by
      ext <;> norm_num [a₀, e₁]
    rw [hsub, Prod.isTopologicallyNilpotent_iff]
    exact ⟨Padic.isPseudoUniformizer_p.isTopologicallyNilpotent,
      Padic.isPseudoUniformizer_p.isTopologicallyNilpotent⟩
  have he₁_sub_idem : IsIdempotentElem e₁ := Subtype.ext he₁_idem.eq
  have hē : IsIdempotentElem (CanonicalReduction.mk (ℚ_[2] × ℚ_[3]) a₀) := by
    rw [hmk_eq]
    exact he₁_sub_idem.map (CanonicalReduction.mk (ℚ_[2] × ℚ_[3]))
  refine ⟨a₀, hē, ?_, ?_, ?_, ?_⟩
  · intro ha₀_idem
    have hfst : (3 : ℚ_[2]) * 3 = 3 := congrArg (fun p : ℚ_[2] × ℚ_[3] ↦ p.1)
      (congrArg Subtype.val ha₀_idem.eq)
    norm_num at hfst
  · rw [hmk_eq, Ne, CanonicalReduction.mk_eq_zero_iff, Prod.isTopologicallyNilpotent_iff]
    rintro ⟨h1, -⟩
    obtain ⟨n, hn⟩ := h1.exists_pow_mem_of_mem_nhds (Metric.ball_mem_nhds (0 : ℚ_[2]) one_pos)
    simp [e₁] at hn
  · rw [hmk_eq, ← map_one (CanonicalReduction.mk (ℚ_[2] × ℚ_[3])), Ne,
      CanonicalReduction.mk_eq_mk_iff]
    intro hnil
    have hsub1 :
        ((e₁ : ℚ_[2] × ℚ_[3]) - ((1 : powerBoundedSubring (ℚ_[2] × ℚ_[3])) : ℚ_[2] × ℚ_[3])) =
          ((0 : ℚ_[2]), (-1 : ℚ_[3])) := by
      ext <;> norm_num [e₁]
    rw [hsub1, Prod.isTopologicallyNilpotent_iff, isTopologicallyNilpotent_neg] at hnil
    obtain ⟨n, hn⟩ :=
      hnil.2.exists_pow_mem_of_mem_nhds (Metric.ball_mem_nhds (0 : ℚ_[3]) one_pos)
    simp at hn
  · have hsymm := (CanonicalReduction.idempotentEquiv (ℚ_[2] × ℚ_[3])).symm_apply_apply
      ⟨((1 : ℚ_[2]), (0 : ℚ_[3])), he₁_idem⟩
    have heq_sub : (⟨CanonicalReduction.mk (ℚ_[2] × ℚ_[3]) a₀, hē⟩ :
        {ē : CanonicalReduction (ℚ_[2] × ℚ_[3]) // IsIdempotentElem ē}) =
        CanonicalReduction.idempotentEquiv (ℚ_[2] × ℚ_[3])
          ⟨((1 : ℚ_[2]), (0 : ℚ_[3])), he₁_idem⟩ :=
      Subtype.ext hmk_eq
    rw [heq_sub, hsymm]

end NonVacuityWitnesses

end TauCeti.Huber
end
