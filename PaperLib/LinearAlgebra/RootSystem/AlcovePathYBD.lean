module

public import PaperLib.LinearAlgebra.RootSystem.AlcovePath
public import TauCeti.GroupTheory.Coxeter.BraidEquivalence

import TauCeti.GroupTheory.Coxeter.Matsumoto
import TauCeti.LinearAlgebra.RootSystem.BraidRelation
import TauCeti.LinearAlgebra.RootSystem.Flip

/-!
# Yang–Baxter and Deletion Moves on Weight-Space Alcove Paths

Develops the Yang–Baxter `(YB)` and deletion `(D)` moves on root-step sequences `Γ : List ι`
for a finite reduced irreducible crystallographic root pairing `P : RootPairing ι R M N` with base
`b : P.Base` over an Archimedean linearly ordered field `R`, and proves `prop:YBD`: every alcove
path `Γ' ∈ AP(λ)` can be transformed into any reduced alcove path `Γ ∈ RAP(λ)` via a finite
sequence of `(YB)` and `(D)` moves, with every intermediate step remaining in `AP(λ)`.

The proof transfers `(YB)` and `(D)` moves across the bijection `alcovePathEquivAffineWord`
from `PaperLib.LinearAlgebra.RootSystem.AlcovePath`:
- Deletion moves `(D)` (`[α, -α] → []`) correspond to cancelling adjacent equal letters
  `[a, a] → []` in an affine Coxeter word `ω` (`wordToAlcoveRootsFrom_cancel`), and every `(D)`
  move preserves `IsAlcovePathFrom` / `IsAlcovePath` (`IsAlcovePath.of_deletionStep`).
- Yang–Baxter moves `(YB)` (`yangBaxterSeq P α β m ↔ yangBaxterSeq P β α m` of length
  `m = orderOf (s_α * s_β) ≥ 2` when `⟨α, β^∨⟩ ≤ 0`) correspond to Coxeter braid moves
  `CoxeterSystem.IsBraidMove` in `affineCoxeterSystem P.flip b.flip`
  (`wordToAlcoveRootsFrom_braid`), and every `(YB)` move preserves `IsAlcovePathFrom` /
  `IsAlcovePath` (`IsAlcovePath.of_yangBaxterStep`).
- Tits word reduction plus Matsumoto's theorem (`TauCeti.braidEquivalent_of_isReduced_wordProd_eq`)
  then yield `reflTransGen_ybdMove_isAlcovePath_of_isReducedAlcovePath` and
  `reflTransGen_ybdMove_of_isReducedAlcovePath`.

## Main declarations

* `RootPairing.AlcovePath.yangBaxterSeq`, `RootPairing.AlcovePath.DeletionStep`,
  `RootPairing.AlcovePath.YangBaxterStep`, `RootPairing.AlcovePath.YBDMove`
* `RootPairing.AlcovePath.wallNegRoot_pairingIn_nonpos`,
  `RootPairing.AlcovePath.affineCoxeterMatrix_eq_weylGroup_orderOf`: explicit evaluation of the
  affine Coxeter matrix on `Option b.flip.support` via Weyl-group dihedral orders
* `RootPairing.AlcovePath.wordToAlcoveRootsFrom_cancel`,
  `RootPairing.AlcovePath.wordToAlcoveRootsFrom_braid`: transport of Coxeter cancellations and
  braid moves to `(D)` and `(YB)` moves
* `RootPairing.AlcovePath.IsAlcovePath.of_deletionStep`,
  `RootPairing.AlcovePath.IsAlcovePath.of_yangBaxterStep`,
  `RootPairing.AlcovePath.IsAlcovePath.of_ybdMove`,
  `RootPairing.AlcovePath.IsAlcovePath.of_reflTransGen_ybdMove`: preservation of `AP(λ)`
* `RootPairing.AlcovePath.reflTransGen_ybdMove_isAlcovePath_of_isReducedAlcovePath`,
  `RootPairing.AlcovePath.reflTransGen_ybdMove_of_isReducedAlcovePath`: `prop:YBD`
* `RootPairing.AlcovePath.alcovePathYBD_witness_A_two`: `[Nontrivial]` `A₂` non-vacuity witness
-/

public section

namespace RootPairing.AlcovePath

/-! ### Yang–Baxter and Deletion Moves on Root Sequences -/

section Moves

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The dihedral root-step sequence of length `m` starting with `α` and alternating reflections
`s_α, s_β`: `m = 0 ↦ []`, `m = 1 ↦ [α]`, `m = 2 ↦ [α, s_α β]`, `m = 3 ↦ [α, s_α β, s_α s_β α]`,
etc. When `(s_α s_β)^m = 1` (e.g. `m = 2, 3, 4, 6` for `⟨α, β^∨⟩ ≤ 0`), this equals
`[α, s_α β, ..., s_β α, β]`. -/
def yangBaxterSeq (α β : ι) : ℕ → List ι
  | 0 => []
  | m + 1 => α :: (yangBaxterSeq β α m).map (P.reflectionPerm α)

@[simp] theorem yangBaxterSeq_zero (α β : ι) : yangBaxterSeq P α β 0 = [] := (rfl)

@[simp] theorem yangBaxterSeq_succ (α β : ι) (m : ℕ) :
    yangBaxterSeq P α β (m + 1) = α :: (yangBaxterSeq P β α m).map (P.reflectionPerm α) := (rfl)

@[simp] theorem length_yangBaxterSeq (α β : ι) (m : ℕ) :
    (yangBaxterSeq P α β m).length = m := by
  induction m generalizing α β with | zero => rfl | succ m ih => simp [ih]

/-- **Deletion move `(D)`**: deletes an adjacent opposite-root pair `[α, P.reflectionPerm α α]`. -/
inductive DeletionStep : List ι → List ι → Prop
  | mk (pre suf : List ι) (α : ι) :
      DeletionStep (pre ++ [α, P.reflectionPerm α α] ++ suf) (pre ++ suf)

/-- **Yang–Baxter move `(YB)`**: for `α, β` with `P.pairingIn ℤ α β ≤ 0` and finite dihedral order
`2 ≤ m`, replaces `yangBaxterSeq P α β m` by `yangBaxterSeq P β α m` in context. -/
inductive YangBaxterStep [P.IsValuedIn ℤ] : List ι → List ι → Prop
  | mk (pre suf : List ι) (α β : ι) (m : ℕ)
      (hnonpos : P.pairingIn ℤ α β ≤ 0) (hm : 2 ≤ m)
      (hord : orderOf (RootPairing.weylGroup.ofIdx P α * RootPairing.weylGroup.ofIdx P β) = m) :
      YangBaxterStep
        (pre ++ yangBaxterSeq P α β m ++ suf)
        (pre ++ yangBaxterSeq P β α m ++ suf)

/-- A single **(YBD) move** is either a deletion move `(D)` or a Yang–Baxter move `(YB)`. -/
def YBDMove [P.IsValuedIn ℤ] (Γ₁ Γ₂ : List ι) : Prop :=
  DeletionStep P Γ₁ Γ₂ ∨ YangBaxterStep P Γ₁ Γ₂

/-- Definitional unfolding of `YBDMove`. -/
lemma ybdMove_def [P.IsValuedIn ℤ] (Γ₁ Γ₂ : List ι) :
    YBDMove P Γ₁ Γ₂ = (DeletionStep P Γ₁ Γ₂ ∨ YangBaxterStep P Γ₁ Γ₂) := (rfl)

@[simp, grind =] theorem ybdMove_iff [P.IsValuedIn ℤ] {Γ₁ Γ₂ : List ι} :
    YBDMove P Γ₁ Γ₂ ↔ DeletionStep P Γ₁ Γ₂ ∨ YangBaxterStep P Γ₁ Γ₂ := Iff.rfl

theorem DeletionStep.append_left (pre : List ι) {Γ₁ Γ₂ : List ι} (h : DeletionStep P Γ₁ Γ₂) :
    DeletionStep P (pre ++ Γ₁) (pre ++ Γ₂) := by
  cases h with | mk p s α => simpa [List.append_assoc] using DeletionStep.mk (pre ++ p) s α

theorem DeletionStep.append_right {Γ₁ Γ₂ : List ι} (h : DeletionStep P Γ₁ Γ₂) (suf : List ι) :
    DeletionStep P (Γ₁ ++ suf) (Γ₂ ++ suf) := by
  cases h with | mk p s α => simpa [List.append_assoc] using DeletionStep.mk p (s ++ suf) α

theorem YangBaxterStep.symm [CharZero R] [P.IsCrystallographic] [Finite ι]
    {Γ₁ Γ₂ : List ι} (h : YangBaxterStep P Γ₁ Γ₂) : YangBaxterStep P Γ₂ Γ₁ := by
  cases h with
  | mk p s α β m hle hm hord =>
    have hle' : P.pairingIn ℤ β α ≤ 0 := by
      by_contra hpos; push Not at hpos
      have := (P.zero_lt_pairingIn_iff' ℤ (i := β) (j := α)).mp hpos
      omega
    have hord' :
        orderOf (RootPairing.weylGroup.ofIdx P β * RootPairing.weylGroup.ofIdx P α) = m := by
      have hinv : (RootPairing.weylGroup.ofIdx P α * RootPairing.weylGroup.ofIdx P β)⁻¹ =
          RootPairing.weylGroup.ofIdx P β * RootPairing.weylGroup.ofIdx P α := by
        simp [mul_inv_rev]
      rw [← hinv, orderOf_inv, hord]
    exact YangBaxterStep.mk p s β α m hle' hm hord'

theorem YangBaxterStep.append_left [P.IsValuedIn ℤ] (pre : List ι) {Γ₁ Γ₂ : List ι}
    (h : YangBaxterStep P Γ₁ Γ₂) : YangBaxterStep P (pre ++ Γ₁) (pre ++ Γ₂) := by
  cases h with
  | mk p s α β m hle hm hord =>
    simpa [List.append_assoc] using YangBaxterStep.mk (pre ++ p) s α β m hle hm hord

theorem YangBaxterStep.append_right [P.IsValuedIn ℤ] {Γ₁ Γ₂ : List ι}
    (h : YangBaxterStep P Γ₁ Γ₂) (suf : List ι) : YangBaxterStep P (Γ₁ ++ suf) (Γ₂ ++ suf) := by
  cases h with
  | mk p s α β m hle hm hord =>
    simpa [List.append_assoc] using YangBaxterStep.mk p (s ++ suf) α β m hle hm hord

theorem YBDMove.append_left [P.IsValuedIn ℤ] (pre : List ι) {Γ₁ Γ₂ : List ι}
    (h : YBDMove P Γ₁ Γ₂) : YBDMove P (pre ++ Γ₁) (pre ++ Γ₂) :=
  h.elim (fun h ↦ Or.inl (h.append_left P pre)) (fun h ↦ Or.inr (h.append_left P pre))

theorem YBDMove.append_right [P.IsValuedIn ℤ] {Γ₁ Γ₂ : List ι}
    (h : YBDMove P Γ₁ Γ₂) (suf : List ι) : YBDMove P (Γ₁ ++ suf) (Γ₂ ++ suf) :=
  h.elim (fun h ↦ Or.inl (h.append_right P suf)) (fun h ↦ Or.inr (h.append_right P suf))

end Moves

/-! ### Affine Coxeter Matrix Orders and Word-to-Root Transport -/

section AffineCoxeterOrder

variable {ι R M N : Type*} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

private lemma conj_constVAdd_affineCoreflection (r : ι) (c : ℤ) (x₀ : M) :
    AffineEquiv.constVAdd R M (-x₀) * P.flip.affineCoreflection r (c : R) *
        AffineEquiv.constVAdd R M x₀ =
      P.flip.affineCoreflection r ((c : R) - P.coroot' r x₀) := by
  ext x
  simp only [AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.constVAdd_apply, vadd_eq_add,
    P.flip.affineCoreflection_apply, P.flip.coreflection_eq_flip_reflection, map_add, sub_smul]
  rw [P.flip.flip.reflection_apply]
  change -x₀ + ((x₀ - P.coroot' r x₀ • P.root r) + P.flip.flip.reflection r x +
    (c : R) • P.root r) =
    P.flip.flip.reflection r x + ((c : R) • P.root r - P.coroot' r x₀ • P.root r)
  abel

private lemma exists_coroot'_eq_pair (r₁ r₂ : ι) (c₁ c₂ : R)
    (hli : LinearIndependent R ![P.coroot r₁, P.coroot r₂]) :
    ∃ x₀ : M, P.coroot' r₁ x₀ = c₁ ∧ P.coroot' r₂ x₀ = c₂ := by
  let φ : M →ₗ[R] (Fin 2 → R) :=
    { toFun := fun x ↦ ![P.coroot' r₁ x, P.coroot' r₂ x]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun a x ↦ by ext i; fin_cases i <;> simp }
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨f, hf0, hf_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    set a₀ := f (Pi.single 0 1); set a₁ := f (Pi.single 1 1)
    have hvec_f : ∀ v : Fin 2 → R, f v = a₀ * v 0 + a₁ * v 1 := fun v ↦ by
      have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
      conv_lhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hne0 : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
      by_contra h0; push Not at h0
      exact hf0 (LinearMap.ext fun v ↦ by simp [hvec_f v, h0.1, h0.2])
    have hlin : a₀ • P.coroot r₁ + a₁ • P.coroot r₂ = 0 := P.flip.toPerfPair.injective <| by
      ext x
      have hx : f (φ x) = 0 := hf_ker (LinearMap.mem_range_self φ x)
      rw [hvec_f] at hx
      simpa [φ, a₀, a₁] using hx
    have hfin := Fintype.linearIndependent_iff.mp hli ![a₀, a₁]
      (by simpa [Fin.sum_univ_two] using hlin)
    rcases hne0 with h | h
    · exact h (hfin 0)
    · exact h (hfin 1)
  obtain ⟨x₀, hx₀⟩ := hsurj ![c₁, c₂]
  exact ⟨x₀, congrFun hx₀ 0, congrFun hx₀ 1⟩

private lemma pow_affineCoreflection_zero_mul_apply (r₁ r₂ : ι) (n : ℕ) (x : M) :
    ((P.flip.affineCoreflection r₁ 0 * P.flip.affineCoreflection r₂ 0) ^ n) x =
      ((RootPairing.weylGroup.ofIdx P r₁ * RootPairing.weylGroup.ofIdx P r₂) ^ n) • x := by
  have hstep : ∀ y : M,
      (P.flip.affineCoreflection r₁ 0 * P.flip.affineCoreflection r₂ 0) y =
        (RootPairing.weylGroup.ofIdx P r₁ * RootPairing.weylGroup.ofIdx P r₂) • y := by
    intro y
    change P.flip.affineCoreflection r₁ 0 (P.flip.affineCoreflection r₂ 0 y) = _
    rw [P.flip.affineCoreflection_apply, P.flip.affineCoreflection_apply,
      P.flip.coreflection_eq_flip_reflection, P.flip.coreflection_eq_flip_reflection]
    simp only [zero_smul, add_zero, mul_smul, RootPairing.weylGroup.ofIdx_smul]
    rfl
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', AffineEquiv.coe_mul, Function.comp_apply, mul_smul, ih, hstep]

private lemma orderOf_affineCoreflection_mul_of_linearIndependent (r₁ r₂ : ι) (c₁ c₂ : ℤ)
    (hli : LinearIndependent R ![P.coroot r₁, P.coroot r₂]) :
    orderOf ((⟨P.flip.affineCoreflection r₁ (c₁ : R),
        P.flip.affineCoreflection_mem_affineWeylGroup r₁ c₁⟩ : P.flip.affineWeylGroup) *
      ⟨P.flip.affineCoreflection r₂ (c₂ : R),
        P.flip.affineCoreflection_mem_affineWeylGroup r₂ c₂⟩) =
      orderOf (RootPairing.weylGroup.ofIdx P r₁ * RootPairing.weylGroup.ofIdx P r₂) := by
  obtain ⟨x₀, hx1, hx2⟩ := exists_coroot'_eq_pair P r₁ r₂ (c₁ : R) (c₂ : R) hli
  set t := AffineEquiv.constVAdd R M (-x₀)
  have ht_inv : t⁻¹ = AffineEquiv.constVAdd R M x₀ := by ext x; simp [t, AffineEquiv.inv_def]
  have conj_eq : ∀ (r : ι) (c : ℤ), P.coroot' r x₀ = (c : R) →
      t * P.flip.affineCoreflection r (c : R) * t⁻¹ =
        P.flip.affineCoreflection r 0 := fun r c h ↦ by
    rw [ht_inv, conj_constVAdd_affineCoreflection, h, sub_self]
  let cAut : (M ≃ᵃ[R] M) ≃* (M ≃ᵃ[R] M) :=
    { toFun := fun g ↦ t * g * t⁻¹, invFun := fun g ↦ t⁻¹ * g * t
      left_inv := fun g ↦ by group, right_inv := fun g ↦ by group
      map_mul' := fun _ _ ↦ by group }
  have hconj_ord : orderOf (t * (P.flip.affineCoreflection r₁ (c₁ : R) *
      P.flip.affineCoreflection r₂ (c₂ : R)) * t⁻¹) =
      orderOf (P.flip.affineCoreflection r₁ (c₁ : R) *
        P.flip.affineCoreflection r₂ (c₂ : R)) := MulEquiv.orderOf_eq cAut _
  have hmul_conj : t * (P.flip.affineCoreflection r₁ (c₁ : R) *
      P.flip.affineCoreflection r₂ (c₂ : R)) * t⁻¹ =
      P.flip.affineCoreflection r₁ 0 * P.flip.affineCoreflection r₂ 0 := by
    calc t * (P.flip.affineCoreflection r₁ (c₁ : R) * P.flip.affineCoreflection r₂ (c₂ : R)) * t⁻¹
        = (t * P.flip.affineCoreflection r₁ (c₁ : R) * t⁻¹) *
            (t * P.flip.affineCoreflection r₂ (c₂ : R) * t⁻¹) := by group
      _ = P.flip.affineCoreflection r₁ 0 * P.flip.affineCoreflection r₂ 0 := by
            rw [conj_eq r₁ c₁ hx1, conj_eq r₂ c₂ hx2]
  have hpow_iff : ∀ n : ℕ,
      (P.flip.affineCoreflection r₁ 0 * P.flip.affineCoreflection r₂ 0) ^ n = 1 ↔
        (RootPairing.weylGroup.ofIdx P r₁ * RootPairing.weylGroup.ofIdx P r₂) ^ n = 1 := fun n ↦ by
    constructor
    · intro h
      refine RootPairing.weylGroup.eq_one_of_smul_eq_self fun x ↦ ?_
      rw [← pow_affineCoreflection_zero_mul_apply P r₁ r₂ n x, h]; rfl
    · intro h; ext x
      rw [pow_affineCoreflection_zero_mul_apply P r₁ r₂ n x, h, one_smul]; rfl
  let u : P.flip.affineWeylGroup :=
    ⟨P.flip.affineCoreflection r₁ (c₁ : R), P.flip.affineCoreflection_mem_affineWeylGroup r₁ c₁⟩ *
    ⟨P.flip.affineCoreflection r₂ (c₂ : R), P.flip.affineCoreflection_mem_affineWeylGroup r₂ c₂⟩
  have hord_sub : orderOf u = orderOf u.1 := (Subgroup.orderOf_coe u).symm
  change orderOf u = _
  rw [hord_sub, show u.1 = P.flip.affineCoreflection r₁ (c₁ : R) *
    P.flip.affineCoreflection r₂ (c₂ : R) from rfl, ← hconj_ord, hmul_conj]
  exact orderOf_eq_orderOf_iff.mpr hpow_iff

private lemma pairingIn_reflectionPerm_self_left [CharZero R] [P.IsValuedIn ℤ] (i j : ι) :
    P.pairingIn ℤ (P.reflectionPerm i i) j = -P.pairingIn ℤ i j :=
  FaithfulSMul.algebraMap_injective ℤ R <| by
    rw [map_neg, P.algebraMap_pairingIn ℤ, P.algebraMap_pairingIn ℤ,
      ← P.root_coroot'_eq_pairing, P.root_reflectionPerm, P.reflection_apply_self, map_neg,
      P.root_coroot'_eq_pairing]

private lemma pairingIn_reflectionPerm_self_right [CharZero R] [P.IsValuedIn ℤ] (i j : ι) :
    P.pairingIn ℤ i (P.reflectionPerm j j) = -P.pairingIn ℤ i j :=
  FaithfulSMul.algebraMap_injective ℤ R <| by
    rw [map_neg, P.algebraMap_pairingIn ℤ, P.algebraMap_pairingIn ℤ,
      ← P.root_coroot'_eq_pairing, P.coroot'_reflectionPerm_self, LinearMap.neg_apply,
      P.root_coroot'_eq_pairing]

section MatrixEval

variable [LinearOrder R] [IsStrictOrderedRing R] (b : P.Base) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- For distinct walls `a₁ ≠ a₂` of `A_∘`, the outward-pointing roots satisfy `⟨α₁, α₂^∨⟩ ≤ 0`. -/
theorem wallNegRoot_pairingIn_nonpos {a₁ a₂ : Option b.flip.support} (hne : a₁ ≠ a₂) :
    P.pairingIn ℤ (wallNegRoot P b a₁).1 (wallNegRoot P b a₂).1 ≤ 0 := by
  have : P.flip.IsReduced := P.instFlipIsReduced
  have : P.flip.IsIrreducible := inferInstance
  rcases a₁ with _ | i₁ <;> rcases a₂ with _ | i₂
  · exact absurd rfl hne
  · rw [wallNegRoot_none, wallNegRoot_some, pairingIn_reflectionPerm_self_right,
      ← P.pairingIn_flip ℤ i₂.1 b.flip.highestRoot]
    linarith [b.flip.pairingIn_highestRoot_right_nonneg (b.flip.isPos_of_mem_support i₂.2)]
  · rw [wallNegRoot_some, wallNegRoot_none, pairingIn_reflectionPerm_self_left,
      ← P.pairingIn_flip ℤ b.flip.highestRoot i₁.1]
    linarith [b.flip.pairingIn_highestRoot_nonneg i₁.2]
  · have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg some h)
    rw [wallNegRoot_some, wallNegRoot_some, pairingIn_reflectionPerm_self_left,
      pairingIn_reflectionPerm_self_right, neg_neg, ← P.pairingIn_flip ℤ i₂.1 i₁.1]
    exact b.flip.cartanMatrix_le_zero_of_ne i₂ i₁ hi.symm

omit [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
private lemma affineSimpleRefl_flip_eq_coreflection (a : Option b.flip.support) :
    (AffineCoxeter.affineSimpleRefl P.flip b.flip a).1 =
      P.flip.affineCoreflection (wallNegRoot P b a).1 ((wallNegRoot P b a).2 : R) := by
  rw [AffineCoxeter.coe_affineSimpleRefl]
  rcases a with _ | i
  · rw [AffineCoxeter.affineWallReflection_eq_wallParam, AffineCoxeter.wallParam_none,
      wallNegRoot_none]
  · rw [AffineCoxeter.affineWallReflection_eq_wallParam, AffineCoxeter.wallParam_some,
      wallNegRoot_some]
    exact (AffineCoxeter.affineCoreflection_reflectionPerm_self P.flip i.1 0).symm

omit [Nonempty ι] [P.IsIrreducible] in
private lemma weylGroup_orderOf_of_linearIndependent (r₁ r₂ : ι)
    (hli : LinearIndependent R ![P.coroot r₁, P.coroot r₂]) :
    orderOf (RootPairing.weylGroup.ofIdx P r₁ * RootPairing.weylGroup.ofIdx P r₂) ≠ 0 := by
  have : P.flip.IsReduced := P.instFlipIsReduced
  have hcw := P.coxeterWeightIn_mem_set_of_isCrystallographic r₁ r₂
  have hne4 : P.coxeterWeightIn ℤ r₁ r₂ ≠ 4 := by
    have h4 := (P.flip.linearIndependent_iff_coxeterWeightIn_ne_four ℤ (i := r₁) (j := r₂)).mp hli
    simpa [RootPairing.coxeterWeightIn, RootPairing.pairingIn_flip, mul_comm] using h4
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcw
  rcases hcw with h | h | h | h | h
  · have h0 := (P.coxeterWeightIn_eq_zero_iff r₁ r₂).mp h
    have h0' : P.pairingIn ℤ r₂ r₁ = 0 := by
      have hp := (P.pairing_eq_zero_iff' (i := r₁) (j := r₂)).mp
        (by rw [← P.algebraMap_pairingIn ℤ, h0, map_zero])
      rwa [← P.algebraMap_pairingIn ℤ, FaithfulSMul.algebraMap_eq_zero_iff] at hp
    have hcomm := RootPairing.weylGroup.commute_ofIdx_of_isOrthogonal P ⟨by
      rw [← P.algebraMap_pairingIn ℤ, h0, map_zero], by
      rw [← P.algebraMap_pairingIn ℤ, h0', map_zero]⟩
    refine orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, ?_⟩) |>.ne'
    rw [hcomm.mul_pow, pow_two, pow_two, RootPairing.weylGroup.ofIdx_mul_self,
      RootPairing.weylGroup.ofIdx_mul_self, one_mul]
  · have h' : P.pairing r₁ r₂ * P.pairing r₂ r₁ = 1 := by
      simpa [RootPairing.coxeterWeightIn, ← P.algebraMap_pairingIn ℤ] using
        congrArg (algebraMap ℤ R) h
    rw [RootPairing.weylGroup.orderOf_ofIdx_mul_ofIdx_eq_three P r₁ r₂ h' (by norm_num)]; norm_num
  · have h' : P.pairing r₁ r₂ * P.pairing r₂ r₁ = 2 := by
      simpa [RootPairing.coxeterWeightIn, ← P.algebraMap_pairingIn ℤ] using
        congrArg (algebraMap ℤ R) h
    rw [RootPairing.weylGroup.orderOf_ofIdx_mul_ofIdx_eq_four P r₁ r₂ h' (by norm_num)]; norm_num
  · have h' : P.pairing r₁ r₂ * P.pairing r₂ r₁ = 3 := by
      simpa [RootPairing.coxeterWeightIn, ← P.algebraMap_pairingIn ℤ] using
        congrArg (algebraMap ℤ R) h
    rw [RootPairing.weylGroup.orderOf_ofIdx_mul_ofIdx_eq_six P r₁ r₂ h'
      (by norm_num) (by norm_num)]
    norm_num
  · exact absurd h hne4

omit [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
private lemma pow_affineCoreflection_translate_apply (r₁ r₂ : ι) (c₁ c₂ : ℤ)
    (hroot : P.root r₁ = -P.root r₂) (hcor : P.coroot r₁ = -P.coroot r₂) (k : ℕ) (x : M) :
    ((P.flip.affineCoreflection r₁ (c₁ : R) * P.flip.affineCoreflection r₂ (c₂ : R)) ^ k) x =
      x + (k : R) • (((c₁ + c₂ : ℤ) : R) • P.root r₁) := by
  have hcor' : P.coroot' r₂ = -P.coroot' r₁ := by
    have := congrArg (fun v ↦ -P.flip.toPerfPair v) hcor
    simpa using this.symm
  have hroot2 : P.root r₂ = -P.root r₁ := by
    have := congrArg (fun v : M ↦ -v) hroot; simpa using this.symm
  have hstep : ∀ y : M, (P.flip.affineCoreflection r₁ (c₁ : R) *
      P.flip.affineCoreflection r₂ (c₂ : R)) y = y + ((c₁ + c₂ : ℤ) : R) • P.root r₁ := by
    intro y
    simp only [AffineEquiv.coe_mul, Function.comp_apply, P.flip.affineCoreflection_apply,
      P.flip.coreflection_eq_flip_reflection, P.flip.flip.reflection_apply]
    change P.reflection r₁ (P.reflection r₂ y + (c₂ : R) • P.root r₂) + (c₁ : R) • P.root r₁ = _
    rw [map_add, map_smul, P.reflection_apply, P.reflection_apply, hroot2, hcor',
      LinearMap.neg_apply, map_sub, map_smul, map_neg, map_neg,
      show P.coroot' r₁ (P.root r₁) = 2 from P.pairing_same r₁,
      P.reflection_apply_self, Int.cast_add]
    module
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AffineEquiv.coe_mul, Function.comp_apply, ih, hstep]
    simp only [Nat.cast_succ, add_smul, one_smul]; abel

/-- For distinct walls `a₁ ≠ a₂` of `A_∘`, the affine Coxeter matrix entry
`affineCoxeterMatrix P.flip b.flip a₁ a₂` equals either `0` (in rank `1`, where
`b.flip.highestRoot = i.1` and `s_{a₁} * s_{a₂}` is an infinite translation) or
`orderOf (weylGroup.ofIdx P r₁ * weylGroup.ofIdx P r₂) ≥ 2`. -/
theorem affineCoxeterMatrix_eq_weylGroup_orderOf {a₁ a₂ : Option b.flip.support} (hne : a₁ ≠ a₂) :
    (AffineCoxeter.affineCoxeterMatrix P.flip b.flip a₁ a₂ = 0 ∧
      orderOf (RootPairing.weylGroup.ofIdx P (wallNegRoot P b a₁).1 *
        RootPairing.weylGroup.ofIdx P (wallNegRoot P b a₂).1) = 1) ∨
    (2 ≤ AffineCoxeter.affineCoxeterMatrix P.flip b.flip a₁ a₂ ∧
      AffineCoxeter.affineCoxeterMatrix P.flip b.flip a₁ a₂ =
        orderOf (RootPairing.weylGroup.ofIdx P (wallNegRoot P b a₁).1 *
          RootPairing.weylGroup.ofIdx P (wallNegRoot P b a₂).1)) := by
  have : P.flip.IsReduced := P.instFlipIsReduced
  have : P.flip.IsIrreducible := inferInstance
  set r₁ := (wallNegRoot P b a₁).1; set c₁ := (wallNegRoot P b a₁).2
  set r₂ := (wallNegRoot P b a₂).1; set c₂ := (wallNegRoot P b a₂).2
  let g₁ : P.flip.affineWeylGroup :=
    ⟨P.flip.affineCoreflection r₁ (c₁ : R), P.flip.affineCoreflection_mem_affineWeylGroup r₁ c₁⟩
  let g₂ : P.flip.affineWeylGroup :=
    ⟨P.flip.affineCoreflection r₂ (c₂ : R), P.flip.affineCoreflection_mem_affineWeylGroup r₂ c₂⟩
  have hM_def : AffineCoxeter.affineCoxeterMatrix P.flip b.flip a₁ a₂ = orderOf (g₁ * g₂) := by
    rw [AffineCoxeter.affineCoxeterMatrix_apply]
    congr 1; apply Subtype.ext
    change (AffineCoxeter.affineSimpleRefl P.flip b.flip a₁).1 *
        (AffineCoxeter.affineSimpleRefl P.flip b.flip a₂).1 =
      P.flip.affineCoreflection r₁ (c₁ : R) * P.flip.affineCoreflection r₂ (c₂ : R)
    rw [affineSimpleRefl_flip_eq_coreflection P b, affineSimpleRefl_flip_eq_coreflection P b]
  have hM_ge_two : 2 ≤ AffineCoxeter.affineCoxeterMatrix P.flip b.flip a₁ a₂ ∨
      AffineCoxeter.affineCoxeterMatrix P.flip b.flip a₁ a₂ = 0 := by
    have hneq1 := (AffineCoxeter.affineCoxeterMatrix P.flip b.flip).off_diagonal a₁ a₂ hne
    omega
  by_cases hli : LinearIndependent R ![P.coroot r₁, P.coroot r₂]
  · have hord := orderOf_affineCoreflection_mul_of_linearIndependent P r₁ r₂ c₁ c₂ hli
    rw [← hM_def] at hord
    have hne0 := weylGroup_orderOf_of_linearIndependent P r₁ r₂ hli
    right; refine ⟨?_, hord⟩
    rcases hM_ge_two with h2 | h0
    · exact h2
    · exact absurd (h0 ▸ hord) hne0.symm
  · have hcor_neg : P.coroot r₁ = -P.coroot r₂ := by
      have hcw4 : P.flip.coxeterWeightIn ℤ r₁ r₂ = 4 := by
        by_contra hne4
        exact hli ((P.flip.linearIndependent_iff_coxeterWeightIn_ne_four ℤ).mpr hne4)
      have hmem := P.flip.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed r₁ r₂
      have hle0 : P.flip.pairingIn ℤ r₂ r₁ ≤ 0 := by
        simpa [RootPairing.pairingIn_flip] using wallNegRoot_pairingIn_nonpos P b hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h
      all_goals
        have h1 : P.flip.pairingIn ℤ r₁ r₂ = _ := congrArg Prod.fst h
        have h2 : P.flip.pairingIn ℤ r₂ r₁ = _ := congrArg Prod.snd h
        dsimp at h1 h2
        try (rw [RootPairing.coxeterWeightIn, h1, h2] at hcw4; exact absurd hcw4 (by decide))
      · exfalso; omega
      · have h1' : P.flip.pairingIn ℤ r₁ (P.flip.reflectionPerm r₂ r₂) = 2 := by
          rw [pairingIn_reflectionPerm_self_right, h1]; norm_num
        have h2' : P.flip.pairingIn ℤ (P.flip.reflectionPerm r₂ r₂) r₁ = 2 := by
          rw [pairingIn_reflectionPerm_self_left, h2]; norm_num
        have h_eq := (P.flip.pairingIn_two_two_iff ℤ r₁ (P.flip.reflectionPerm r₂ r₂)).mp
          ⟨h1', h2'⟩
        simp [h_eq]
    have hroot_neg : P.root r₁ = -P.root r₂ := by
      have h_eq : r₁ = P.reflectionPerm r₂ r₂ := by
        apply P.coroot.injective; simpa [P.coroot_reflectionPerm] using hcor_neg
      rw [h_eq, P.root_reflectionPerm, P.reflection_apply_self]
    have hw1 : RootPairing.weylGroup.ofIdx P r₁ * RootPairing.weylGroup.ofIdx P r₂ = 1 := by
      refine RootPairing.weylGroup.eq_one_of_smul_eq_self fun y ↦ ?_
      have hcor' : P.coroot' r₁ = -P.coroot' r₂ := by
        have := congrArg P.flip.toPerfPair hcor_neg; simpa using this
      rw [mul_smul, RootPairing.weylGroup.ofIdx_smul, RootPairing.weylGroup.ofIdx_smul]
      change P.reflection r₁ (P.reflection r₂ y) = y
      have href : P.reflection r₁ = P.reflection r₂ := by
        ext z; simp [P.reflection_apply, hroot_neg, hcor']
      rw [href]
      have hsmul : P.reflection r₂ (P.reflection r₂ y) =
          (RootPairing.weylGroup.ofIdx P r₂ * RootPairing.weylGroup.ofIdx P r₂) • y := by
        rw [mul_smul, RootPairing.weylGroup.ofIdx_smul, RootPairing.weylGroup.ofIdx_smul]; rfl
      rw [hsmul, RootPairing.weylGroup.ofIdx_mul_self, one_smul]
    have hM0 : AffineCoxeter.affineCoxeterMatrix P.flip b.flip a₁ a₂ = 0 := by
      have hsub : orderOf (g₁ * g₂) = orderOf (g₁ * g₂).1 := (Subgroup.orderOf_coe (g₁ * g₂)).symm
      rw [hM_def, hsub, orderOf_eq_zero_iff']
      intro n hn hpow
      have h0 := congrArg (fun f : M ≃ᵃ[R] M ↦ f 0) hpow
      change ((P.flip.affineCoreflection r₁ (c₁ : R) *
          P.flip.affineCoreflection r₂ (c₂ : R)) ^ n) 0 = 0 at h0
      rw [pow_affineCoreflection_translate_apply P r₁ r₂ c₁ c₂ hroot_neg hcor_neg n 0,
        zero_add, smul_smul, smul_eq_zero] at h0
      have hc_ne : c₁ + c₂ ≠ 0 := by
        rcases a₁ with _ | i₁ <;> rcases a₂ with _ | i₂
        · exact absurd rfl hne
        · simp [c₁, c₂]
        · simp [c₁, c₂]
        · exfalso
          have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg some h)
          have hli_sim := b.flip.linearIndependent_pair_of_ne hi
          have hneg : P.coroot i₁.1 = -P.coroot i₂.1 := by
            have := congrArg (fun x : N ↦ -x) hcor_neg
            simpa [r₁, r₂, wallNegRoot_some] using this
          refine one_ne_zero ((Fintype.linearIndependent_iff.mp hli_sim ![1, 1]) ?_ 0)
          rw [Fin.sum_univ_two]
          change (1 : R) • P.coroot i₁.1 + (1 : R) • P.coroot i₂.1 = 0
          rw [one_smul, one_smul, hneg, neg_add_cancel]
      rcases h0 with hkn | hzero
      · have : (n : R) = 0 := (mul_eq_zero.mp hkn).resolve_right (by exact_mod_cast hc_ne)
        exact hn.ne' (Nat.cast_eq_zero.mp this)
      · exact P.ne_zero r₁ hzero
    left; exact ⟨hM0, by rw [hw1, orderOf_one]⟩

end MatrixEval

end AffineCoxeterOrder

/-! ### Transport of Coxeter Moves and Preservation of Alcove Paths -/

section WordTransport

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

private lemma orderOf_weylGroup_affRootPerm {f : M ≃ᵃ[R] M}
    (hf : f ∈ P.flip.extendedAffineWeylGroup) (r₁ r₂ : ι) :
    orderOf (RootPairing.weylGroup.ofIdx P (affRootPerm P hf r₁) *
        RootPairing.weylGroup.ofIdx P (affRootPerm P hf r₂)) =
      orderOf (RootPairing.weylGroup.ofIdx P r₁ * RootPairing.weylGroup.ofIdx P r₂) := by
  have hsmul_one : ∀ (j : ι) (x : M),
      RootPairing.weylGroup.ofIdx P (affRootPerm P hf j) • (f.linear x) =
        f.linear (RootPairing.weylGroup.ofIdx P j • x) := fun j x ↦ by
    rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.weylGroup.ofIdx_smul]
    change P.reflection (affRootPerm P hf j) (f.linear x) = f.linear (P.reflection j x)
    rw [P.reflection_apply, P.reflection_apply, map_sub, map_smul,
      coroot'_affRootPerm P hf, root_affRootPerm P hf]
  have hpow : ∀ (n : ℕ) (x : M),
      ((RootPairing.weylGroup.ofIdx P (affRootPerm P hf r₁) *
          RootPairing.weylGroup.ofIdx P (affRootPerm P hf r₂)) ^ n) • (f.linear x) =
        f.linear (((RootPairing.weylGroup.ofIdx P r₁ *
          RootPairing.weylGroup.ofIdx P r₂) ^ n) • x) := fun n ↦ by
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ', mul_smul, mul_smul, ih, mul_smul, mul_smul, hsmul_one, hsmul_one]
  rw [orderOf_eq_orderOf_iff]
  refine fun n ↦ ⟨fun h ↦ RootPairing.weylGroup.eq_one_of_smul_eq_self fun x ↦
      f.linear.injective (by rw [← hpow, h, one_smul]),
    fun h ↦ RootPairing.weylGroup.eq_one_of_smul_eq_self fun y ↦ by
      obtain ⟨x, rfl⟩ := f.linear.surjective y; rw [hpow, h, one_smul]⟩

private lemma map_affRootPerm_yangBaxterSeq {f : M ≃ᵃ[R] M}
    (hf : f ∈ P.flip.extendedAffineWeylGroup) (α β : ι) (m : ℕ) :
    (yangBaxterSeq P α β m).map (affRootPerm P hf) =
      yangBaxterSeq P (affRootPerm P hf α) (affRootPerm P hf β) m := by
  induction m generalizing α β with
  | zero => rfl
  | succ m ih =>
    simp only [yangBaxterSeq_succ, List.map_cons, List.map_map, ← ih β α]
    exact congrArg (_ :: ·) (List.map_congr_left fun j _ ↦ affRootPerm_reflectionPerm P hf α j)

variable (b : P.Base) [Finite ι] [Nonempty ι] [P.IsCrystallographic]

private lemma wordToAlcoveRootsFrom_one_alternatingWord
    (a₁ a₂ : Option b.flip.support) (m : ℕ) :
    wordToAlcoveRootsFrom P b 1 (CoxeterSystem.alternatingWord a₁ a₂ m) =
      if Even m then yangBaxterSeq P (wallNegRoot P b a₁).1 (wallNegRoot P b a₂).1 m
      else yangBaxterSeq P (wallNegRoot P b a₂).1 (wallNegRoot P b a₁).1 m := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    rw [CoxeterSystem.alternatingWord_succ']
    by_cases hm : Even m
    · have hm' : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp only [hm, hm', ↓reduceIte, wordToAlcoveRootsFrom_cons, affRootPerm_one, one_mul]
      rw [← mul_one (AffineCoxeter.affineSimpleRefl P.flip b.flip a₂),
        wordToAlcoveRootsFrom_mul P b (AffineCoxeter.affineSimpleRefl P.flip b.flip a₂) 1,
        ih, yangBaxterSeq_succ]
      simp only [hm, ↓reduceIte]
      exact congrArg (_ :: ·) (List.map_congr_left fun j _ ↦ affRootPerm_affineSimpleRefl P b a₂ j)
    · have hm' : Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp only [hm, hm', ↓reduceIte, wordToAlcoveRootsFrom_cons, affRootPerm_one, one_mul]
      rw [← mul_one (AffineCoxeter.affineSimpleRefl P.flip b.flip a₁),
        wordToAlcoveRootsFrom_mul P b (AffineCoxeter.affineSimpleRefl P.flip b.flip a₁) 1,
        ih, yangBaxterSeq_succ]
      simp only [hm, ↓reduceIte]
      exact congrArg (_ :: ·) (List.map_congr_left fun j _ ↦ affRootPerm_affineSimpleRefl P b a₁ j)

private lemma wordToAlcoveRootsFrom_alternatingWord (g : P.flip.affineWeylGroup)
    (a₁ a₂ : Option b.flip.support) (m : ℕ) :
    wordToAlcoveRootsFrom P b g (CoxeterSystem.alternatingWord a₁ a₂ m) =
      if Even m then
        yangBaxterSeq P
          (affRootPerm P (P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2)
            (wallNegRoot P b a₁).1)
          (affRootPerm P (P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2)
            (wallNegRoot P b a₂).1) m
      else
        yangBaxterSeq P
          (affRootPerm P (P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2)
            (wallNegRoot P b a₂).1)
          (affRootPerm P (P.flip.affineWeylGroup_le_extendedAffineWeylGroup g.2)
            (wallNegRoot P b a₁).1) m := by
  rw [← mul_one g, wordToAlcoveRootsFrom_mul P b g 1,
    wordToAlcoveRootsFrom_one_alternatingWord P b a₁ a₂ m]
  split_ifs <;> exact map_affRootPerm_yangBaxterSeq P _ _ _ m

/-- Cancelling an adjacent duplicate `[a, a]` in an affine Coxeter word corresponds to a deletion
move `(D)` under `wordToAlcoveRootsFrom`. -/
theorem wordToAlcoveRootsFrom_cancel (g : P.flip.affineWeylGroup)
    (pre suf : List (Option b.flip.support)) (a : Option b.flip.support) :
    DeletionStep P
      (wordToAlcoveRootsFrom P b g (pre ++ [a, a] ++ suf))
      (wordToAlcoveRootsFrom P b g (pre ++ suf)) := by
  set h := g * AffineCoxeter.affineWordProd P.flip b.flip pre
  set hh := P.flip.affineWeylGroup_le_extendedAffineWeylGroup h.2
  have haa : AffineCoxeter.affineWordProd P.flip b.flip [a, a] = 1 := by
    simp [AffineCoxeter.affineWordProd_cons, AffineCoxeter.affineSimpleRefl_mul_self]
  have hpair : wordToAlcoveRootsFrom P b h [a, a] =
      [affRootPerm P hh (wallNegRoot P b a).1,
        P.reflectionPerm (affRootPerm P hh (wallNegRoot P b a).1)
          (affRootPerm P hh (wallNegRoot P b a).1)] := by
    simp only [wordToAlcoveRootsFrom_cons, wordToAlcoveRootsFrom_nil, List.cons.injEq,
      true_and, and_true]
    rw [affRootPerm_mul P hh
        (P.flip.affineWeylGroup_le_extendedAffineWeylGroup
          (AffineCoxeter.affineSimpleRefl P.flip b.flip a).2),
      affRootPerm_affineSimpleRefl P b a, affRootPerm_reflectionPerm P hh]
  rw [wordToAlcoveRootsFrom_append, wordToAlcoveRootsFrom_append,
    wordToAlcoveRootsFrom_append, AffineCoxeter.affineWordProd_append, haa, mul_one, hpair]
  exact DeletionStep.mk _ _ _

variable [P.IsReduced] [P.IsIrreducible] [Archimedean R]

/-- Replacing a nondegenerate braid subword (`a₁ ≠ a₂` with finite dihedral order `m ≥ 2`) in an
affine Coxeter word corresponds to a Yang–Baxter move `(YB)` under `wordToAlcoveRootsFrom`. -/
theorem wordToAlcoveRootsFrom_braidWord_ne (g : P.flip.affineWeylGroup)
    (pre suf : List (Option b.flip.support)) {a₁ a₂ : Option b.flip.support} (hne : a₁ ≠ a₂)
    (hm0 : AffineCoxeter.affineCoxeterMatrix P.flip b.flip a₁ a₂ ≠ 0) :
    YangBaxterStep P
      (wordToAlcoveRootsFrom P b g
        (pre ++ CoxeterSystem.braidWord (AffineCoxeter.affineCoxeterMatrix P.flip b.flip) a₁ a₂
          ++ suf))
      (wordToAlcoveRootsFrom P b g
        (pre ++ CoxeterSystem.braidWord (AffineCoxeter.affineCoxeterMatrix P.flip b.flip) a₂ a₁
          ++ suf)) := by
  have : P.flip.IsReduced := P.instFlipIsReduced
  set M := AffineCoxeter.affineCoxeterMatrix P.flip b.flip
  set m := M a₁ a₂
  have hm_sym : M a₂ a₁ = m := M.symmetric a₂ a₁
  have hm_info := (affineCoxeterMatrix_eq_weylGroup_orderOf P b hne).resolve_left (fun h ↦ hm0 h.1)
  have hbraid_prod : AffineCoxeter.affineWordProd P.flip b.flip (CoxeterSystem.braidWord M a₁ a₂) =
      AffineCoxeter.affineWordProd P.flip b.flip (CoxeterSystem.braidWord M a₂ a₁) := by
    rw [← AffineCoxeter.affineCoxeterSystem_wordProd,
      ← AffineCoxeter.affineCoxeterSystem_wordProd]
    exact (AffineCoxeter.affineCoxeterSystem P.flip b.flip).wordProd_braidWord_eq a₁ a₂
  set h := g * AffineCoxeter.affineWordProd P.flip b.flip pre
  set hh := P.flip.affineWeylGroup_le_extendedAffineWeylGroup h.2
  set α := affRootPerm P hh (wallNegRoot P b a₁).1
  set β := affRootPerm P hh (wallNegRoot P b a₂).1
  have hnonpos : P.pairingIn ℤ α β ≤ 0 := by
    rw [pairingIn_affRootPerm]; exact wallNegRoot_pairingIn_nonpos P b hne
  have hord : orderOf (RootPairing.weylGroup.ofIdx P α * RootPairing.weylGroup.ofIdx P β) = m := by
    rw [orderOf_weylGroup_affRootPerm, ← hm_info.2]
  rw [wordToAlcoveRootsFrom_append, wordToAlcoveRootsFrom_append,
    wordToAlcoveRootsFrom_append, wordToAlcoveRootsFrom_append,
    AffineCoxeter.affineWordProd_append, AffineCoxeter.affineWordProd_append, hbraid_prod,
    CoxeterSystem.braidWord, CoxeterSystem.braidWord, hm_sym, show M a₁ a₂ = m from rfl,
    wordToAlcoveRootsFrom_alternatingWord, wordToAlcoveRootsFrom_alternatingWord]
  by_cases hm_ev : Even m
  · simp only [hm_ev, ↓reduceIte]; exact YangBaxterStep.mk _ _ α β m hnonpos hm_info.1 hord
  · simp only [hm_ev, ↓reduceIte]; exact (YangBaxterStep.mk _ _ α β m hnonpos hm_info.1 hord).symm P

/-- A Coxeter braid move `IsBraidMove` in `affineCoxeterMatrix P.flip b.flip` maps under
`wordToAlcoveRootsFrom` either to equality (in the degenerate `a₁ = a₂` or `M a₁ a₂ = 0` cases)
or to a Yang–Baxter move `(YB)`. -/
theorem wordToAlcoveRootsFrom_braid (g : P.flip.affineWeylGroup)
    {ω₁ ω₂ : List (Option b.flip.support)}
    (h : CoxeterSystem.IsBraidMove (AffineCoxeter.affineCoxeterMatrix P.flip b.flip) ω₁ ω₂) :
    wordToAlcoveRootsFrom P b g ω₁ = wordToAlcoveRootsFrom P b g ω₂ ∨
      YangBaxterStep P (wordToAlcoveRootsFrom P b g ω₁) (wordToAlcoveRootsFrom P b g ω₂) := by
  cases h with
  | mk pre suf a₁ a₂ =>
    by_cases heq : a₁ = a₂
    · subst heq; exact Or.inl rfl
    · by_cases hm0 : AffineCoxeter.affineCoxeterMatrix P.flip b.flip a₁ a₂ = 0
      · have hm0' : AffineCoxeter.affineCoxeterMatrix P.flip b.flip a₂ a₁ = 0 := by
          rw [(AffineCoxeter.affineCoxeterMatrix P.flip b.flip).symmetric, hm0]
        left; simp only [CoxeterSystem.braidWord, hm0, hm0', CoxeterSystem.alternatingWord]
      · exact Or.inr (wordToAlcoveRootsFrom_braidWord_ne P b g pre suf heq hm0)

/-- **Deletion moves preserve alcove paths**: applying a `(D)` move to a valid alcove path from `A`
to `B` yields a valid alcove path from `A` to `B`. -/
theorem IsAlcovePathFrom.of_deletionStep {A B : Set M} {Γ₁ Γ₂ : List ι}
    (hΓ₁ : IsAlcovePathFrom P b A B Γ₁) (hdel : DeletionStep P Γ₁ Γ₂) :
    IsAlcovePathFrom P b A B Γ₂ := by
  cases hdel with
  | mk pre suf α =>
    rw [List.append_assoc] at hΓ₁
    obtain ⟨A₁, hpre, hrest⟩ := (isAlcovePathFrom_append_iff P b).mp hΓ₁
    obtain ⟨A₃, hpair, hsuf⟩ := (isAlcovePathFrom_append_iff P b).mp hrest
    obtain ⟨g₁, hg₁, rfl⟩ := (isAlcove_iff P b).mp (hpair.start_isAlcove P b)
    obtain ⟨g₃, hg₃, rfl⟩ := (isAlcove_iff P b).mp (hpair.end_isAlcove P b)
    obtain ⟨ω, hω_prod, hω_roots⟩ :=
      exists_wordToAlcoveRootsFrom_of_isAlcovePathFrom P b ⟨g₁, hg₁⟩ ⟨g₃, hg₃⟩ hpair
    have hlen : ω.length = 2 := by simpa using congrArg List.length hω_roots
    rcases ω with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    simp only [wordToAlcoveRootsFrom_cons, wordToAlcoveRootsFrom_nil, List.cons.injEq,
      and_true] at hω_roots
    have h2 := hω_roots.2
    rw [affRootPerm_mul P (P.flip.affineWeylGroup_le_extendedAffineWeylGroup hg₁)
        (P.flip.affineWeylGroup_le_extendedAffineWeylGroup
          (AffineCoxeter.affineSimpleRefl P.flip b.flip a₁).2),
      affRootPerm_affineSimpleRefl P b a₁, ← hω_roots.1, ← affRootPerm_reflectionPerm P] at h2
    have ha : a₂ = a₁ := wallNegRoot_fst_injective P b
      ((P.reflectionPerm (wallNegRoot P b a₁).1).injective
        (affRootPerm_injective P (P.flip.affineWeylGroup_le_extendedAffineWeylGroup hg₁) h2))
    subst ha
    have hg_eq : (⟨g₁, hg₁⟩ : P.flip.affineWeylGroup) = ⟨g₃, hg₃⟩ := by
      rw [← hω_prod]
      simp [AffineCoxeter.affineWordProd_cons, AffineCoxeter.affineSimpleRefl_mul_self]
    rw [← congrArg (fun x : P.flip.affineWeylGroup ↦ x.1 '' weightAlcove P b) hg_eq] at hsuf
    exact hpre.append P b hsuf

/-- Applying a deletion move `(D)` to an alcove path in `AP(λ)` keeps it in `AP(λ)`. -/
theorem IsAlcovePath.of_deletionStep {lam : M} {Γ₁ Γ₂ : List ι}
    (hΓ₁ : IsAlcovePath P b lam Γ₁) (hdel : DeletionStep P Γ₁ Γ₂) :
    IsAlcovePath P b lam Γ₂ := by
  rw [isAlcovePath_def] at hΓ₁ ⊢; exact IsAlcovePathFrom.of_deletionStep P b hΓ₁ hdel

/-- **Yang–Baxter moves preserve alcove paths**: applying a `(YB)` move to a valid alcove path
from `A` to `B` yields a valid alcove path from `A` to `B`. -/
theorem IsAlcovePathFrom.of_yangBaxterStep {A B : Set M} {Γ₁ Γ₂ : List ι}
    (hΓ₁ : IsAlcovePathFrom P b A B Γ₁) (hyb : YangBaxterStep P Γ₁ Γ₂) :
    IsAlcovePathFrom P b A B Γ₂ := by
  have : P.flip.IsReduced := P.instFlipIsReduced
  cases hyb with
  | mk pre suf α β m hnonpos hm hord =>
    rw [List.append_assoc] at hΓ₁
    obtain ⟨A₁, hpre, hrest⟩ := (isAlcovePathFrom_append_iff P b).mp hΓ₁
    obtain ⟨A₂, hmid, hsuf⟩ := (isAlcovePathFrom_append_iff P b).mp hrest
    obtain ⟨g₁, hg₁, rfl⟩ := (isAlcove_iff P b).mp (hmid.start_isAlcove P b)
    obtain ⟨g₂, hg₂, rfl⟩ := (isAlcove_iff P b).mp (hmid.end_isAlcove P b)
    obtain ⟨ω, hω_prod, hω_roots⟩ :=
      exists_wordToAlcoveRootsFrom_of_isAlcovePathFrom P b ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hmid
    have hlen : ω.length = m := by simpa using congrArg List.length hω_roots
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    rcases ω with _ | ⟨a₁, _ | ⟨a₂, ω_rest⟩⟩
    · simp at hlen
    · simp at hlen
    · set gg₁ : P.flip.affineWeylGroup := ⟨g₁, hg₁⟩
      set hgg₁ := P.flip.affineWeylGroup_le_extendedAffineWeylGroup gg₁.2
      simp only [wordToAlcoveRootsFrom_cons, yangBaxterSeq_succ, List.map_cons,
        List.cons.injEq] at hω_roots
      have hα : affRootPerm P hgg₁ (wallNegRoot P b a₁).1 = α := hω_roots.1
      have hβ_eq : affRootPerm P hgg₁ (wallNegRoot P b a₂).1 = β := by
        have hstep1 := hω_roots.2.1
        rw [affRootPerm_mul P hgg₁
            (P.flip.affineWeylGroup_le_extendedAffineWeylGroup
              (AffineCoxeter.affineSimpleRefl P.flip b.flip a₁).2),
          affRootPerm_affineSimpleRefl P b a₁, affRootPerm_reflectionPerm P hgg₁, hα] at hstep1
        exact (P.reflectionPerm α).injective hstep1
      have hord_wall : orderOf (RootPairing.weylGroup.ofIdx P (wallNegRoot P b a₁).1 *
          RootPairing.weylGroup.ofIdx P (wallNegRoot P b a₂).1) = m' + 2 := by
        rw [← orderOf_weylGroup_affRootPerm P hgg₁, hα, hβ_eq, hord]
      have hne : a₁ ≠ a₂ := by
        rintro rfl; rw [RootPairing.weylGroup.ofIdx_mul_self, orderOf_one] at hord_wall; omega
      set M := AffineCoxeter.affineCoxeterMatrix P.flip b.flip
      have hM_eq : M a₁ a₂ = m' + 2 := by
        rcases affineCoxeterMatrix_eq_weylGroup_orderOf P b hne with ⟨_, h1⟩ | ⟨_, hEq⟩
        · omega
        · exact hEq.trans hord_wall
      have hM_sym : M a₂ a₁ = m' + 2 := (M.symmetric a₂ a₁).trans hM_eq
      let w_from := if Even (m' + 2) then CoxeterSystem.braidWord M a₁ a₂
        else CoxeterSystem.braidWord M a₂ a₁
      let w_to := if Even (m' + 2) then CoxeterSystem.braidWord M a₂ a₁
        else CoxeterSystem.braidWord M a₁ a₂
      have hw_from_roots : wordToAlcoveRootsFrom P b gg₁ w_from =
          yangBaxterSeq P α β (m' + 2) := by
        dsimp only [w_from]; split_ifs with hev
        · rw [CoxeterSystem.braidWord, hM_eq, wordToAlcoveRootsFrom_alternatingWord, hα, hβ_eq]
          simp only [hev, ↓reduceIte]
        · rw [CoxeterSystem.braidWord, hM_sym, wordToAlcoveRootsFrom_alternatingWord, hα, hβ_eq]
          simp only [hev, ↓reduceIte]
      have hw_to_roots : wordToAlcoveRootsFrom P b gg₁ w_to =
          yangBaxterSeq P β α (m' + 2) := by
        dsimp only [w_to]; split_ifs with hev
        · rw [CoxeterSystem.braidWord, hM_sym, wordToAlcoveRootsFrom_alternatingWord, hα, hβ_eq]
          simp only [hev, ↓reduceIte]
        · rw [CoxeterSystem.braidWord, hM_eq, wordToAlcoveRootsFrom_alternatingWord, hα, hβ_eq]
          simp only [hev, ↓reduceIte]
      have hω_eq : a₁ :: a₂ :: ω_rest = w_from :=
        wordToAlcoveRootsFrom_injective P b gg₁ (by
          rw [hw_from_roots]
          simp only [wordToAlcoveRootsFrom_cons, yangBaxterSeq_succ, List.map_cons,
            hω_roots.1, hω_roots.2.1, hω_roots.2.2])
      have hprod_eq : AffineCoxeter.affineWordProd P.flip b.flip w_to =
          AffineCoxeter.affineWordProd P.flip b.flip w_from := by
        set cs := AffineCoxeter.affineCoxeterSystem P.flip b.flip
        rw [← AffineCoxeter.affineCoxeterSystem_wordProd,
          ← AffineCoxeter.affineCoxeterSystem_wordProd]
        dsimp only [w_to, w_from]
        split_ifs <;> exact cs.wordProd_braidWord_eq _ _
      have hmid' : IsAlcovePathFrom P b (gg₁.1 '' weightAlcove P b)
          ((⟨g₂, hg₂⟩ : P.flip.affineWeylGroup).1 '' weightAlcove P b)
          (yangBaxterSeq P β α (m' + 2)) := by
        have hpath := isAlcovePathFrom_wordToAlcoveRootsFrom P b gg₁ w_to
        rwa [hw_to_roots, hprod_eq, ← hω_eq, hω_prod] at hpath
      rw [List.append_assoc]; exact hpre.append P b (hmid'.append P b hsuf)

/-- Applying a Yang–Baxter move `(YB)` to an alcove path in `AP(λ)` keeps it in `AP(λ)`. -/
theorem IsAlcovePath.of_yangBaxterStep {lam : M} {Γ₁ Γ₂ : List ι}
    (hΓ₁ : IsAlcovePath P b lam Γ₁) (hyb : YangBaxterStep P Γ₁ Γ₂) :
    IsAlcovePath P b lam Γ₂ := by
  rw [isAlcovePath_def] at hΓ₁ ⊢; exact IsAlcovePathFrom.of_yangBaxterStep P b hΓ₁ hyb

/-- Applying any `(YBD)` move to an alcove path in `AP(λ)` keeps it in `AP(λ)`. -/
theorem IsAlcovePath.of_ybdMove {lam : M} {Γ₁ Γ₂ : List ι}
    (hΓ₁ : IsAlcovePath P b lam Γ₁) (h : YBDMove P Γ₁ Γ₂) :
    IsAlcovePath P b lam Γ₂ :=
  h.elim (hΓ₁.of_deletionStep P b) (hΓ₁.of_yangBaxterStep P b)

/-- Any finite sequence of `(YBD)` moves starting from an alcove path in `AP(λ)` stays in
`AP(λ)`. -/
theorem IsAlcovePath.of_reflTransGen_ybdMove {lam : M} {Γ₁ Γ₂ : List ι}
    (hΓ₁ : IsAlcovePath P b lam Γ₁) (h : Relation.ReflTransGen (YBDMove P) Γ₁ Γ₂) :
    IsAlcovePath P b lam Γ₂ := by
  induction h with
  | refl => exact hΓ₁
  | tail _ hstep ih => exact ih.of_ybdMove P b hstep

end WordTransport

/-! ### Tits Word Reduction and `prop:YBD` -/

section PropYBD

private inductive CoxeterYBDMove {B : Type*} (M : CoxeterMatrix B) : List B → List B → Prop
  | cancel (pre suf : List B) (a : B) : CoxeterYBDMove M (pre ++ [a, a] ++ suf) (pre ++ suf)
  | braid {ω₁ ω₂ : List B} (h : CoxeterSystem.IsBraidMove M ω₁ ω₂) : CoxeterYBDMove M ω₁ ω₂

private theorem reflTransGen_coxeterYBDMove_of_braidEquivalent {B : Type*} {M : CoxeterMatrix B}
    {ω₁ ω₂ : List B} (h : CoxeterSystem.BraidEquivalent M ω₁ ω₂) :
    Relation.ReflTransGen (CoxeterYBDMove M) ω₁ ω₂ := by
  have hrev : ∀ {u v : List B}, Relation.ReflTransGen (CoxeterSystem.IsBraidMove M) u v →
      Relation.ReflTransGen (CoxeterSystem.IsBraidMove M) v u := fun huv ↦ by
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hs.symm) ih
  have hbraid : Relation.ReflTransGen (CoxeterSystem.IsBraidMove M) ω₁ ω₂ :=
    h.induction_on Relation.ReflTransGen.single (fun _ ↦ Relation.ReflTransGen.refl)
      (fun h' ↦ hrev h') (fun h₁ h₂ ↦ Relation.ReflTransGen.trans h₁ h₂)
  exact Relation.ReflTransGen.mono (fun _ _ hb ↦ CoxeterYBDMove.braid hb) _ _ hbraid

private theorem coxeterYBDMove_wordProd_eq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {ω₁ ω₂ : List B} (h : CoxeterYBDMove M ω₁ ω₂) :
    cs.wordProd ω₁ = cs.wordProd ω₂ := by
  cases h with
  | cancel pre suf a => simp [cs.wordProd_append, cs.wordProd_cons]
  | braid hb => exact hb.wordProd_eq cs

/-- **Tits' word-reduction theorem**: every Coxeter word `ω'` spelling the same element as a
reduced word `ω` can be transformed into `ω` by finitely many braid moves and adjacent-pair
cancellations `[a, a] → []`. -/
private theorem reflTransGen_coxeterYBDMove_of_isReduced {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {ω' ω : List B}
    (hω : cs.IsReduced ω) (hprod : cs.wordProd ω' = cs.wordProd ω) :
    Relation.ReflTransGen (CoxeterYBDMove M) ω' ω := by
  suffices H : ∀ n : ℕ, ∀ ω' : List B, ω'.length ≤ n → cs.wordProd ω' = cs.wordProd ω →
      Relation.ReflTransGen (CoxeterYBDMove M) ω' ω from H ω'.length ω' le_rfl hprod
  intro n
  induction n with
  | zero =>
    intro ω' hlen hp
    obtain rfl : ω' = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    exact reflTransGen_coxeterYBDMove_of_braidEquivalent
      (TauCeti.braidEquivalent_of_isReduced_wordProd_eq cs (by simp [CoxeterSystem.IsReduced])
        hω hp)
  | succ n ih =>
    intro ω' hlen hp
    by_cases hred' : cs.IsReduced ω'
    · exact reflTransGen_coxeterYBDMove_of_braidEquivalent
        (TauCeti.braidEquivalent_of_isReduced_wordProd_eq cs hred' hω hp)
    · classical
      have hex : ∃ k, ¬ cs.IsReduced (ω'.take (k + 1)) :=
        ⟨ω'.length, by rwa [List.take_of_length_le (by omega)]⟩
      set k := Nat.find hex
      have hk : ¬ cs.IsReduced (ω'.take (k + 1)) := Nat.find_spec hex
      have hu_red : cs.IsReduced (ω'.take k) := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0]; simp [CoxeterSystem.IsReduced]
        · have h := Nat.find_min hex (m := k - 1) (by omega)
          rwa [not_not, show k - 1 + 1 = k by omega] at h
      have hklt : k < ω'.length := by
        by_contra hge; rw [List.take_of_length_le (by omega)] at hu_red; exact hred' hu_red
      set u := ω'.take k; set a := ω'[k]; set suf := ω'.drop (k + 1)
      have hlen_u : u.length = k := by simp [u]; omega
      have hlen_u1 : (ω'.take (k + 1)).length = k + 1 := by simp; omega
      have htake_eq : ω'.take (k + 1) = u ++ [a] := by
        rw [← List.take_concat_get hklt, List.concat_eq_append]
      have hprod_u1 : cs.wordProd (ω'.take (k + 1)) = cs.wordProd u * cs.simple a := by
        rw [htake_eq, cs.wordProd_append, cs.wordProd_singleton]
      have hdesc : cs.IsRightDescent (cs.wordProd u) a := by
        by_contra hnot; rw [cs.not_isRightDescent_iff] at hnot
        exact hk (show cs.length (cs.wordProd (ω'.take (k + 1))) = (ω'.take (k + 1)).length by
          rw [hprod_u1, hnot, hu_red.eq, hlen_u, hlen_u1])
      obtain ⟨u', hu'_red, hu'_prod⟩ := cs.exists_isReduced (cs.wordProd u * cs.simple a)
      have hu'a_prod : cs.wordProd (u' ++ [a]) = cs.wordProd u := by
        rw [cs.wordProd_append, cs.wordProd_singleton, ← hu'_prod,
          cs.simple_mul_simple_cancel_right]
      have hu'a_red : cs.IsReduced (u' ++ [a]) := by
        rw [CoxeterSystem.IsReduced, hu'a_prod, List.length_append, List.length_singleton,
          ← hu'_red.eq, ← hu'_prod, cs.isRightDescent_iff.mp hdesc]
      have hbraid_u : CoxeterSystem.BraidEquivalent M u (u' ++ [a]) :=
        TauCeti.braidEquivalent_of_isReduced_wordProd_eq cs hu_red hu'a_red hu'a_prod.symm
      have hω'_split : ω' = u ++ (a :: suf) := by
        have := List.take_append_drop (k + 1) ω'
        rw [htake_eq, List.append_assoc] at this; exact this.symm
      have hbraid_full : CoxeterSystem.BraidEquivalent M ω' (u' ++ [a, a] ++ suf) := by
        simpa [hω'_split, List.append_assoc] using hbraid_u.append_right (a :: suf)
      have hstep2 : CoxeterYBDMove M (u' ++ [a, a] ++ suf) (u' ++ suf) :=
        CoxeterYBDMove.cancel u' suf a
      have hlen_u' : u'.length + 1 = k := by simpa [hlen_u] using hbraid_u.length_eq.symm
      have hlen_short : (u' ++ suf).length ≤ n := by
        simp only [List.length_append, List.length_drop, suf]; omega
      have hprod_short : cs.wordProd (u' ++ suf) = cs.wordProd ω := by
        rw [← coxeterYBDMove_wordProd_eq cs hstep2, ← hbraid_full.wordProd_eq cs, hp]
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.tail (reflTransGen_coxeterYBDMove_of_braidEquivalent hbraid_full)
          hstep2)
        (ih (u' ++ suf) hlen_short hprod_short)

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] [Archimedean R]

/-- **YBD reduction on alcove paths (`prop:YBD`)**: every alcove path `Γ' ∈ AP(λ)` can be
transformed into any reduced alcove path `Γ ∈ RAP(λ)` via a finite sequence of Yang–Baxter `(YB)`
and deletion `(D)` moves. -/
theorem reflTransGen_ybdMove_of_isReducedAlcovePath {lam : M} (hlam : lam ∈ P.weightLattice)
    {Γ' Γ : List ι} (hΓ' : IsAlcovePath P b lam Γ') (hΓ : IsReducedAlcovePath P b lam Γ) :
    Relation.ReflTransGen (YBDMove P) Γ' Γ := by
  have : P.flip.IsReduced := P.instFlipIsReduced
  have hΓ_path : IsAlcovePath P b lam Γ := ((isReducedAlcovePath_iff P b).mp hΓ).1
  set cs := AffineCoxeter.affineCoxeterSystem P.flip b.flip
  set ω' := (alcovePathEquivAffineWord P b hlam ⟨Γ', hΓ'⟩).1
  set ω := (alcovePathEquivAffineWord P b hlam ⟨Γ, hΓ_path⟩).1
  have hω_red : cs.IsReduced ω :=
    (isReducedAlcovePath_iff_isReduced P b hlam ⟨Γ, hΓ_path⟩).mp hΓ
  have hprod : cs.wordProd ω' = cs.wordProd ω := by
    rw [AffineCoxeter.affineCoxeterSystem_wordProd, AffineCoxeter.affineCoxeterSystem_wordProd,
      (alcovePathEquivAffineWord P b hlam ⟨Γ', hΓ'⟩).2,
      (alcovePathEquivAffineWord P b hlam ⟨Γ, hΓ_path⟩).2]
  have hlift : ∀ {u₁ u₂ : List (Option b.flip.support)},
      Relation.ReflTransGen (CoxeterYBDMove (AffineCoxeter.affineCoxeterMatrix P.flip b.flip))
        u₁ u₂ →
      Relation.ReflTransGen (YBDMove P) (wordToAlcoveRoots P b u₁) (wordToAlcoveRoots P b u₂) := by
    intro u₁ u₂ hrel
    induction hrel with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      cases hstep with
      | cancel pre suf a =>
        have hdel := wordToAlcoveRootsFrom_cancel P b 1 pre suf a
        rw [← wordToAlcoveRoots_def, ← wordToAlcoveRoots_def] at hdel
        exact Relation.ReflTransGen.tail ih (Or.inl hdel)
      | braid hb =>
        rcases wordToAlcoveRootsFrom_braid P b 1 hb with heq | hyb
        · rw [← wordToAlcoveRoots_def, ← wordToAlcoveRoots_def] at heq; rwa [← heq]
        · rw [← wordToAlcoveRoots_def, ← wordToAlcoveRoots_def] at hyb
          exact Relation.ReflTransGen.tail ih (Or.inr hyb)
  have hres := hlift (reflTransGen_coxeterYBDMove_of_isReduced cs hω_red hprod)
  rwa [wordToAlcoveRoots_alcovePathEquivAffineWord P b hlam ⟨Γ', hΓ'⟩,
    wordToAlcoveRoots_alcovePathEquivAffineWord P b hlam ⟨Γ, hΓ_path⟩] at hres

/-- **Alcove-path-preserving YBD reduction (`prop:YBD`)**: every alcove path `Γ' ∈ AP(λ)` can be
transformed into any reduced alcove path `Γ ∈ RAP(λ)` via a finite sequence of `(YB)` and `(D)`
moves such that every intermediate step remains a valid alcove path in `AP(λ)`. -/
theorem reflTransGen_ybdMove_isAlcovePath_of_isReducedAlcovePath {lam : M}
    (hlam : lam ∈ P.weightLattice) {Γ' Γ : List ι}
    (hΓ' : IsAlcovePath P b lam Γ') (hΓ : IsReducedAlcovePath P b lam Γ) :
    Relation.ReflTransGen
      (fun Γ₁ Γ₂ ↦ IsAlcovePath P b lam Γ₁ ∧ IsAlcovePath P b lam Γ₂ ∧ YBDMove P Γ₁ Γ₂)
      Γ' Γ := by
  have h := reflTransGen_ybdMove_of_isReducedAlcovePath P b hlam hΓ' hΓ
  clear hΓ hlam
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hprev hstep ih =>
    have hp₂ := hΓ'.of_reflTransGen_ybdMove P b hprev
    exact Relation.ReflTransGen.tail ih ⟨hp₂, hp₂.of_ybdMove P b hstep, hstep⟩

end PropYBD

/-! ### Non-Vacuity Witness on `A₂` -/

section Witnesses

private lemma alcovePathYBD_witness_of_two_simple {ι R M N : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    {i₁ i₂ : b.flip.support} (hi : i₁ ≠ i₂) :
    let Γ' := wordToAlcoveRoots P b [none, none]
    IsAlcovePath P b 0 Γ' ∧ ¬ IsReducedAlcovePath P b 0 Γ' ∧
      IsReducedAlcovePath P b 0 [] ∧ DeletionStep P Γ' [] ∧
      ∃ Γ₁ Γ₂ : List ι, Γ₁ ≠ Γ₂ ∧ YangBaxterStep P Γ₁ Γ₂ := by
  have : P.flip.IsReduced := P.instFlipIsReduced
  have h0 : (0 : M) ∈ P.weightLattice := zero_mem _
  have hpath' : IsAlcovePath P b 0 (wordToAlcoveRoots P b [none, none]) :=
    isAlcovePath_wordToAlcoveRoots P b h0 (by
      rw [AffineCoxeter.affineWordProd_cons, AffineCoxeter.affineWordProd_cons,
        AffineCoxeter.affineWordProd_nil, mul_one, AffineCoxeter.affineSimpleRefl_mul_self,
        alcoveTranslation_zero])
  have hred0 : IsReducedAlcovePath P b 0 [] :=
    (isReducedAlcovePath_iff P b).mpr ⟨isAlcovePath_zero_nil P b, fun _ _ ↦ Nat.zero_le _⟩
  have hnotred : ¬ IsReducedAlcovePath P b 0 (wordToAlcoveRoots P b [none, none]) := fun h ↦ by
    have hle := ((isReducedAlcovePath_iff P b).mp h).2 [] (isAlcovePath_zero_nil P b); simp at hle
  have hdel : DeletionStep P (wordToAlcoveRoots P b [none, none]) [] := by
    simpa only [List.nil_append, List.append_nil, ← wordToAlcoveRoots_def,
      wordToAlcoveRoots_nil] using wordToAlcoveRootsFrom_cancel P b 1 [] [] none
  have hyb : ∃ Γ₁ Γ₂ : List ι, Γ₁ ≠ Γ₂ ∧ YangBaxterStep P Γ₁ Γ₂ := by
    have ha_ne : (some i₁ : Option b.flip.support) ≠ some i₂ := fun h ↦ hi (Option.some.inj h)
    have hli : LinearIndependent R
        ![P.coroot (wallNegRoot P b (some i₁)).1, P.coroot (wallNegRoot P b (some i₂)).1] := by
      have hli0 := b.flip.linearIndependent_pair_of_ne hi
      rw [Fintype.linearIndependent_iff] at hli0 ⊢
      refine fun g hg k ↦ neg_eq_zero.mp (hli0 (fun j ↦ -g j) ?_ k)
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, wallNegRoot_some,
        P.coroot_reflectionPerm, P.coreflection_apply_self, smul_neg, neg_smul,
        RootPairing.flip_root] using hg
    have hM_ne : AffineCoxeter.affineCoxeterMatrix P.flip b.flip (some i₁) (some i₂) ≠ 0 := by
      have hsub : AffineCoxeter.affineSimpleRefl P.flip b.flip (some i₁) *
          AffineCoxeter.affineSimpleRefl P.flip b.flip (some i₂) =
          ⟨P.flip.affineCoreflection (wallNegRoot P b (some i₁)).1
              ((wallNegRoot P b (some i₁)).2 : R),
            P.flip.affineCoreflection_mem_affineWeylGroup _ _⟩ *
          ⟨P.flip.affineCoreflection (wallNegRoot P b (some i₂)).1
              ((wallNegRoot P b (some i₂)).2 : R),
            P.flip.affineCoreflection_mem_affineWeylGroup _ _⟩ := Subtype.ext <| by
        change (AffineCoxeter.affineSimpleRefl P.flip b.flip (some i₁)).1 *
            (AffineCoxeter.affineSimpleRefl P.flip b.flip (some i₂)).1 = _
        rw [affineSimpleRefl_flip_eq_coreflection P b, affineSimpleRefl_flip_eq_coreflection P b]
        rfl
      rw [AffineCoxeter.affineCoxeterMatrix_apply, hsub,
        orderOf_affineCoreflection_mul_of_linearIndependent P _ _ _ _ hli]
      exact weylGroup_orderOf_of_linearIndependent P _ _ hli
    set M := AffineCoxeter.affineCoxeterMatrix P.flip b.flip
    refine ⟨wordToAlcoveRoots P b (CoxeterSystem.braidWord M (some i₁) (some i₂)),
      wordToAlcoveRoots P b (CoxeterSystem.braidWord M (some i₂) (some i₁)), fun heq ↦ ?_, by
        simpa only [List.nil_append, List.append_nil, ← wordToAlcoveRoots_def] using
          wordToAlcoveRootsFrom_braidWord_ne P b 1 [] [] ha_ne hM_ne⟩
    have hw_eq := wordToAlcoveRoots_injective P b heq
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hM_ne
    have hm'_sym : M (some i₂) (some i₁) = m' + 1 := (M.symmetric _ _).trans hm'
    rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, hm', hm'_sym,
      CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ'] at hw_eq
    have hhead := (List.cons.inj hw_eq).1
    split_ifs at hhead
    · exact ha_ne.symm hhead
    · exact ha_ne hhead
  exact ⟨hpath', hnotred, hred0, hdel, hyb⟩

open scoped TauCeti.DynkinType in
/-- Non-vacuity witness on the `[Nontrivial]` rational `A₂` root system over `ℚ`:
* `Γ' = wordToAlcoveRoots P b [none, none]` is a valid non-reduced alcove path in `AP(0)` linked
  by a single deletion move `(D)` to the reduced empty path `[] ∈ RAP(0)`;
* the two distinct simple walls of `A₂` witness a nontrivial Yang–Baxter move `(YB)` between
  distinct alcove-root sequences. -/
theorem alcovePathYBD_witness_A_two :
    let ht : (TauCeti.DynkinType.A 2).Valid := by decide
    let P := (TauCeti.DynkinType.A 2).rationalRootSystem ht
    let b := (TauCeti.DynkinType.A 2).rationalBase ht
    let Γ' := wordToAlcoveRoots P b [none, none]
    IsAlcovePath P b 0 Γ' ∧ ¬ IsReducedAlcovePath P b 0 Γ' ∧
      IsReducedAlcovePath P b 0 [] ∧ DeletionStep P Γ' [] ∧
      ∃ Γ₁ Γ₂ : List _, Γ₁ ≠ Γ₂ ∧ YangBaxterStep P Γ₁ Γ₂ := by
  have ht : (TauCeti.DynkinType.A 2).Valid := by decide
  let e := (TauCeti.DynkinType.A 2).simpleSupportEquiv ht
  have hi : (⟨(e ⟨0, by decide⟩).1, (e ⟨0, by decide⟩).2⟩ :
      ((TauCeti.DynkinType.A 2).rationalBase ht).flip.support) ≠
      ⟨(e ⟨1, by decide⟩).1, (e ⟨1, by decide⟩).2⟩ := fun h ↦
    absurd (congrArg Fin.val (e.injective (Subtype.ext (congrArg Subtype.val h)))) (by decide)
  exact alcovePathYBD_witness_of_two_simple
    ((TauCeti.DynkinType.A 2).rationalRootSystem ht)
    ((TauCeti.DynkinType.A 2).rationalBase ht) hi

end Witnesses

end RootPairing.AlcovePath
