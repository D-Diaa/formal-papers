module

public import PaperLib.GroupTheory.Formation.Defs
public import PaperLib.GroupTheory.Finite.Hall.Basic
import PaperLib.GroupTheory.Finite.Fitting
import PaperLib.GroupTheory.Finite.UpperPSeries
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Solvable

/-!
# Classes of Finite Groups, $\mathcal{F}$-Residuals, and $\pi$-Separable Groups

This module develops subgroup- and extension-closed classes of finite groups, the unique minimal
normal $\mathcal{F}$-residual $G^{\mathcal{F}}$ and its idempotence
$(G^{\mathcal{F}})^{\mathcal{F}} = G^{\mathcal{F}}$, bridges to `TauCeti.FiniteGroupClass` and
`formationResidual` (`PaperLib.GroupTheory.Formation.Defs`), and $\pi$-separable and
$\pi'$-solvable finite groups.

## Main declarations

- `PaperLib.Group.IsGroupClassAxioms`, `PaperLib.Group.isGroupClassAxioms_empty`,
  `PaperLib.Group.not_exists_normal_quotient_empty`: three-condition closure predicate without
  nonemptiness and the empty-class counterexample.
- `PaperLib.Group.IsGroupClass`, `PaperLib.Group.isGroupClass_of_groupClass`,
  `PaperLib.Group.isGroupClass_isSolvable`, `PaperLib.Group.isGroupClass_isPiGroup`,
  `PaperLib.Group.isGroupClass_isPGroup`, `PaperLib.Group.isGroupClass_of_finiteGroupClass`:
  finite group classes containing the trivial group and closed under isomorphisms, subgroups, and
  extensions, with bridges from ambient `GroupClass` and `TauCeti.FiniteGroupClass`.
- `PaperLib.Subgroup.classResidual`,
  `PaperLib.Subgroup.classResidual_groupClass_eq_formationResidual`,
  `PaperLib.Subgroup.classResidual_mem`, `PaperLib.Subgroup.eq_classResidual_iff`,
  `PaperLib.Subgroup.existsUnique_classResidual`, `PaperLib.Subgroup.classResidual_idem`,
  `PaperLib.Subgroup.commutator_solvableResidual_eq_top`: the unique minimal normal
  $\mathcal{F}$-residual $G^{\mathcal{F}}$, agreement with `formationResidual` on finite groups,
  characteristicity, idempotence, and perfectness of the solvable residual.
- `PaperLib.Group.IsPiSeparable`,
  `PaperLib.Group.IsPiSeparable.piCore_ne_bot_or_piCore_compl_ne_bot`,
  `PaperLib.Group.IsPiPrimeSolvable`: $\pi$-separable groups, nontrivial core dichotomy
  $O_\pi(G) \ne \bot \lor O_{\pi'}(G) \ne \bot$, and $\pi'$-solvable groups.

## References

- Klaus Doerk and Trevor O. Hawkes, *Finite Soluble Groups*, De Gruyter, 1992,
  DOI `10.1515/9783110870138`, ISBN `9783110128925`.
- Bertram Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften, Springer
  Berlin Heidelberg, 1967, DOI `10.1007/978-3-642-64981-3`, ISBN `9783642649820`.
- I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92, American Mathematical
  Society, 2008, DOI `10.1090/gsm/092`, ISBN `9780821843444`.
-/

public section

open scoped Pointwise IsMulCommutative

universe u v

namespace PaperLib

/-! ### 1. Classes of Finite Groups -/

namespace Group

/-- The raw three-condition closure predicate on finite groups in `Type u` consisting of
(i) isomorphism closure, (ii) subgroup closure, and (iii) extension closure, without requiring
nonemptiness. -/
def IsGroupClassAxioms (ℱ : ∀ (H : Type u) [Group H] [Finite H], Prop) : Prop :=
  (∀ {H K : Type u} [Group H] [Finite H] [Group K] [Finite K], (H ≃* K) → (ℱ H ↔ ℱ K)) ∧
  (∀ {H : Type u} [Group H] [Finite H], ℱ H → ∀ K : Subgroup H, ℱ K) ∧
  (∀ {H : Type u} [Group H] [Finite H] (N : Subgroup H) [N.Normal], ℱ N → ℱ (H ⧸ N) → ℱ H)

/-- Definitional expansion of `PaperLib.Group.IsGroupClassAxioms`. -/
theorem isGroupClassAxioms_def (ℱ : ∀ (H : Type u) [Group H] [Finite H], Prop) :
    IsGroupClassAxioms ℱ =
      ((∀ {H K : Type u} [Group H] [Finite H] [Group K] [Finite K], (H ≃* K) → (ℱ H ↔ ℱ K)) ∧
      (∀ {H : Type u} [Group H] [Finite H], ℱ H → ∀ K : Subgroup H, ℱ K) ∧
      (∀ {H : Type u} [Group H] [Finite H] (N : Subgroup H) [N.Normal],
        ℱ N → ℱ (H ⧸ N) → ℱ H)) := by
  rfl

/-- Logical characterization of `PaperLib.Group.IsGroupClassAxioms`. -/
@[grind =]
theorem isGroupClassAxioms_iff (ℱ : ∀ (H : Type u) [Group H] [Finite H], Prop) :
    IsGroupClassAxioms ℱ ↔
      (∀ {H K : Type u} [Group H] [Finite H] [Group K] [Finite K], (H ≃* K) → (ℱ H ↔ ℱ K)) ∧
      (∀ {H : Type u} [Group H] [Finite H], ℱ H → ∀ K : Subgroup H, ℱ K) ∧
      (∀ {H : Type u} [Group H] [Finite H] (N : Subgroup H) [N.Normal],
        ℱ N → ℱ (H ⧸ N) → ℱ H) :=
  Iff.rfl

/-- The empty predicate `fun _ _ _ ↦ False` vacuously satisfies isomorphism, subgroup, and
extension closure. -/
theorem isGroupClassAxioms_empty :
    IsGroupClassAxioms.{u} (fun _ _ _ ↦ False) :=
  ⟨fun _ ↦ Iff.rfl, fun h _ ↦ False.elim h, fun _ _ h _ ↦ False.elim h⟩

/-- On the nontrivial finite group $\mathrm{Multiplicative}\,(\mathbb{Z} / 2\mathbb{Z})$, the empty
class satisfies `PaperLib.Group.IsGroupClassAxioms` yet admits no normal subgroup
$N \trianglelefteq G$ with $G / N \in \emptyset$. -/
theorem not_exists_normal_quotient_empty :
    IsGroupClassAxioms.{0} (fun _ _ _ ↦ False) ∧
      Nontrivial (Multiplicative (ZMod 2)) ∧
      ¬ ∃ (N : Subgroup (Multiplicative (ZMod 2))) (_ : N.Normal),
          (fun (H : Type) [Group H] [Finite H] ↦ False) (Multiplicative (ZMod 2) ⧸ N) := by
  refine ⟨isGroupClassAxioms_empty, inferInstance, ?_⟩
  rintro ⟨_, _, h⟩
  exact h

/-- A *class of finite groups* in `Type u` is a property `ℱ` of finite groups that holds for the
trivial group `ULift.{u} PUnit` and is closed under group isomorphisms, subgroups, and extensions
(without requiring closure under arbitrary quotients). -/
def IsGroupClass (ℱ : ∀ (H : Type u) [Group H] [Finite H], Prop) : Prop :=
  ℱ (ULift.{u} PUnit) ∧ IsGroupClassAxioms ℱ

/-- Definitional expansion of `PaperLib.Group.IsGroupClass`. -/
theorem isGroupClass_def (ℱ : ∀ (H : Type u) [Group H] [Finite H], Prop) :
    IsGroupClass ℱ = (ℱ (ULift.{u} PUnit) ∧ IsGroupClassAxioms ℱ) := by
  rfl

/-- Logical characterization of `Group.IsGroupClass`. -/
@[grind =]
theorem isGroupClass_iff (ℱ : ∀ (H : Type u) [Group H] [Finite H], Prop) :
    IsGroupClass ℱ ↔
      ℱ (ULift.{u} PUnit) ∧
      (∀ {H K : Type u} [Group H] [Finite H] [Group K] [Finite K], (H ≃* K) → (ℱ H ↔ ℱ K)) ∧
      (∀ {H : Type u} [Group H] [Finite H], ℱ H → ∀ K : Subgroup H, ℱ K) ∧
      (∀ {H : Type u} [Group H] [Finite H] (N : Subgroup H) [N.Normal],
        ℱ N → ℱ (H ⧸ N) → ℱ H) := by
  rw [IsGroupClass, isGroupClassAxioms_iff]

section ClassClosure

variable {ℱ : ∀ (H : Type u) [Group H] [Finite H], Prop}

theorem IsGroupClass.trivial (hℱ : IsGroupClass ℱ) : ℱ (ULift.{u} PUnit) :=
  hℱ.1

theorem IsGroupClass.congr (hℱ : IsGroupClass ℱ) {H K : Type u} [Group H] [Finite H]
    [Group K] [Finite K] (e : H ≃* K) : ℱ H ↔ ℱ K :=
  hℱ.2.1 e

theorem IsGroupClass.of_mulEquiv (hℱ : IsGroupClass ℱ) {H K : Type u} [Group H] [Finite H]
    [Group K] [Finite K] (e : H ≃* K) (hH : ℱ H) : ℱ K :=
  (hℱ.congr e).mp hH

theorem IsGroupClass.subgroup (hℱ : IsGroupClass ℱ) {H : Type u} [Group H] [Finite H]
    (hH : ℱ H) (K : Subgroup H) : ℱ K :=
  hℱ.2.2.1 hH K

theorem IsGroupClass.extension (hℱ : IsGroupClass ℱ) {H : Type u} [Group H] [Finite H]
    (N : Subgroup H) [N.Normal] (hN : ℱ N) (hQ : ℱ (H ⧸ N)) : ℱ H :=
  hℱ.2.2.2 N hN hQ

/-- Every subsingleton finite group belongs to any `Group.IsGroupClass`. -/
theorem IsGroupClass.of_subsingleton (hℱ : IsGroupClass ℱ) (H : Type u) [Group H] [Finite H]
    [Subsingleton H] : ℱ H := by
  let e : ULift.{u} PUnit ≃* H :=
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ ⟨PUnit.unit⟩
      left_inv := fun ⟨PUnit.unit⟩ ↦ rfl
      right_inv := fun x ↦ Subsingleton.elim 1 x
      map_mul' := fun _ _ ↦ (mul_one 1).symm }
  exact hℱ.of_mulEquiv e hℱ.trivial

/-- Pullback of membership in `ℱ` along an injective group homomorphism. -/
theorem IsGroupClass.of_injective (hℱ : IsGroupClass ℱ) {H K : Type u} [Group H] [Finite H]
    [Group K] [Finite K] (hK : ℱ K) (f : H →* K) (hf : Function.Injective f) : ℱ H :=
  hℱ.of_mulEquiv (MonoidHom.ofInjective hf).symm (hℱ.subgroup hK f.range)

/-- Closure of a `Group.IsGroupClass` under binary direct products, proved purely from
isomorphism and extension closure. -/
theorem IsGroupClass.prod (hℱ : IsGroupClass ℱ) {G H : Type u} [Group G] [Finite G]
    [Group H] [Finite H] (hG : ℱ G) (hH : ℱ H) : ℱ (G × H) := by
  let N : Subgroup (G × H) := (MonoidHom.fst G H).ker
  let eN : H ≃* N :=
    { toFun := fun h ↦ ⟨(1, h), rfl⟩
      invFun := fun x ↦ x.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨g, h⟩, hg⟩ ↦ Subtype.ext (Prod.ext hg.symm rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (mul_one 1).symm rfl) }
  have hfst : Function.Surjective (MonoidHom.fst G H) := fun g ↦ ⟨(g, 1), rfl⟩
  let eQ : ((G × H) ⧸ N) ≃* G :=
    QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.fst G H) hfst
  exact hℱ.extension N (hℱ.of_mulEquiv eN hH) (hℱ.of_mulEquiv eQ.symm hG)

/-- Subdirect intersection closure: if $G / M \in \mathcal{F}$ and $G / N \in \mathcal{F}$ for
normal subgroups $M, N \trianglelefteq G$, then $G / (M \sqcap N) \in \mathcal{F}$ without needing
quotient closure of $\mathcal{F}$. -/
theorem IsGroupClass.quotient_inf (hℱ : IsGroupClass ℱ) {G : Type u} [Group G] [Finite G]
    {M N : Subgroup G} [M.Normal] [N.Normal] (hM : ℱ (G ⧸ M)) (hN : ℱ (G ⧸ N)) :
    ℱ (G ⧸ (M ⊓ N)) := by
  let φ : G →* (G ⧸ M) × (G ⧸ N) := (QuotientGroup.mk' M).prod (QuotientGroup.mk' N)
  have hker : φ.ker = M ⊓ N := by
    ext g
    simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  let e : (G ⧸ (M ⊓ N)) ≃* φ.range :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
  exact hℱ.of_mulEquiv e.symm (hℱ.subgroup (hℱ.prod hM hN) φ.range)

/-- Pullback of quotient membership along any group homomorphism $f : G \to^* H$: since
$G / f^{-1}(N)$ embeds into $H / N$, membership $H / N \in \mathcal{F}$ implies
$G / f^{-1}(N) \in \mathcal{F}$. -/
theorem IsGroupClass.quotient_comap (hℱ : IsGroupClass ℱ) {G H : Type u} [Group G]
    [Group H] [Finite H] {N : Subgroup H} [N.Normal] (hN : ℱ (H ⧸ N)) (f : G →* H) :
    ℱ (G ⧸ N.comap f) := by
  let ψ : G →* H ⧸ N := (QuotientGroup.mk' N).comp f
  have hker : ψ.ker = N.comap f := by
    ext g
    simp [ψ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  have hnorm : (N.comap f).Normal := by
    rw [← hker]
    infer_instance
  let e : (G ⧸ N.comap f) ≃* ψ.range :=
    (@QuotientGroup.quotientMulEquivOfEq _ _ _ _ hnorm _ hker.symm).trans
      (QuotientGroup.quotientKerEquivRange ψ)
  exact hℱ.of_mulEquiv e.symm (hℱ.subgroup hN ψ.range)

end ClassClosure

/-- Pointwise equivalence invariance of `PaperLib.Group.IsGroupClass`. -/
theorem IsGroupClass.congr_pred {ℱ 𝒢 : ∀ (H : Type u) [Group H] [Finite H], Prop}
    (hℱ : IsGroupClass ℱ)
    (heq : ∀ (H : Type u) [Group H] [Finite H], ℱ H ↔ 𝒢 H) :
    IsGroupClass 𝒢 :=
  ⟨(heq _).mp hℱ.1,
    fun e ↦ (heq _).symm.trans ((hℱ.congr e).trans (heq _)),
    fun hH K ↦ (heq _).mp (hℱ.subgroup ((heq _).mpr hH) K),
    fun N _ hN hQ ↦ (heq _).mp (hℱ.extension N ((heq _).mpr hN) ((heq _).mpr hQ))⟩

/-- Every `TauCeti.FiniteGroupClass` induces a `PaperLib.Group.IsGroupClass`. -/
theorem isGroupClass_of_finiteGroupClass (C : TauCeti.FiniteGroupClass.{u}) :
    IsGroupClass.{u} (fun H _ _ ↦ C.mem H) := by
  have htriv : C.mem (ULift.{u} PUnit) :=
    (C.memFinite_iff (H := ULift.{u} PUnit)).mp C.memFinite_of_subsingleton
  exact ⟨htriv, fun e ↦ C.mem_congr e, fun hH K ↦ C.mem_subgroup hH K,
    fun N _ hN hQ ↦ C.mem_extension N hN hQ⟩

/-- Finite solvable groups form a `PaperLib.Group.IsGroupClass`. -/
theorem isGroupClass_isSolvable :
    IsGroupClass.{u} (fun H _ _ ↦ _root_.Group.IsSolvable H) :=
  (isGroupClass_of_finiteGroupClass TauCeti.finiteGroupClassSolvable.{u}).congr_pred
    TauCeti.finiteGroupClassSolvable_mem_iff

/-- Finite $\pi$-groups for any set $\pi \subseteq \mathbb{N}$ form a
`PaperLib.Group.IsGroupClass`. -/
theorem isGroupClass_isPiGroup (π : Set ℕ) :
    IsGroupClass.{u} (fun H _ _ ↦ IsPiGroup π H) :=
  (isGroupClass_of_finiteGroupClass (TauCeti.finiteGroupClassPi.{u} π)).congr_pred
    (TauCeti.finiteGroupClassPi_mem_iff π)

/-- Finite $p$-groups for any natural number $p$ form a `PaperLib.Group.IsGroupClass`. -/
theorem isGroupClass_isPGroup (p : ℕ) :
    IsGroupClass.{u} (fun H _ _ ↦ IsPGroup p H) :=
  (isGroupClass_of_finiteGroupClass (TauCeti.finiteGroupClassP.{u} p)).congr_pred
    (TauCeti.finiteGroupClassP_mem_iff p)

/-- Non-tautology witness for `PaperLib.Group.IsGroupClass`: the cardinality bound `Nat.card H ≤ 2`
contains the trivial group and is closed under isomorphism and subgroups, yet fails extension
closure on the nontrivial group `Multiplicative (ZMod 2 × ZMod 2)`. -/
theorem not_isGroupClass_card_le_two :
    Nontrivial (Multiplicative (ZMod 2 × ZMod 2)) ∧
      ¬ IsGroupClass.{0} (fun H _ _ ↦ Nat.card H ≤ 2) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hZ2 : Nat.card (Multiplicative (ZMod 2)) ≤ 2 := by
    have hc : Nat.card (Multiplicative (ZMod 2)) = 2 := Nat.card_zmod 2
    omega
  have hprod : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≤ 2 :=
    h.prod hZ2 hZ2
  have hc2 : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
    rw [Nat.card_prod]
    change Nat.card (ZMod 2) * Nat.card (ZMod 2) = 4
    rw [Nat.card_zmod]
  omega

/-- Any ambient `GroupClass` that is isomorphism-, subgroup-, and extension-closed restricts to a
`PaperLib.Group.IsGroupClass` on finite groups. -/
theorem isGroupClass_of_groupClass {ℭ : PaperLib.GroupClass.{u}} (h₁ : PaperLib.IsGroupClass ℭ)
    (h₂ : PaperLib.IsSubgroupClosed ℭ) (h₃ : PaperLib.IsExtensionClosed ℭ) :
    IsGroupClass.{u} (fun H _ _ ↦ ℭ H) :=
  ⟨h₁.of_subsingleton (ULift.{u} PUnit),
    fun e ↦ h₁.congr e,
    fun hH K ↦ (PaperLib.isSubgroupClosed_iff.mp h₂) _ K hH,
    fun N _ hN hQ ↦ (PaperLib.isExtensionClosed_iff.mp h₃) _ N hN hQ⟩

end Group

/-! ### 2. The Unique Minimal Normal $\mathcal{F}$-Residual and Its Idempotence -/

namespace Subgroup

open _root_.Subgroup

section ClassResidual

variable (ℱ : ∀ (H : Type u) [Group H] [Finite H], Prop)
variable (G : Type u) [Group G] [Finite G]

/-- The *$\mathcal{F}$-residual* $G^{\mathcal{F}}$ of a finite group $G$ with respect to a class
$\mathcal{F}$ is the intersection of all normal subgroups $N \trianglelefteq G$ whose quotient
$G / N$ belongs to $\mathcal{F}$. -/
noncomputable def classResidual : _root_.Subgroup G :=
  sInf {N : _root_.Subgroup G | ∃ _ : N.Normal, ℱ (G ⧸ N)}

/-- Definitional expansion of `PaperLib.Subgroup.classResidual`. -/
theorem classResidual_def :
    classResidual ℱ G = sInf {N : _root_.Subgroup G | ∃ _ : N.Normal, ℱ (G ⧸ N)} := by
  rfl

/-- Normality of the $\mathcal{F}$-residual $G^{\mathcal{F}}$ in $G$. -/
instance instNormalClassResidual : (classResidual ℱ G).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  rw [classResidual_def, _root_.Subgroup.mem_sInf] at hx ⊢
  rintro N ⟨hN, hQ⟩
  exact hN.conj_mem x (hx N ⟨hN, hQ⟩) g

variable {ℱ G}

/-- Any normal subgroup $N \trianglelefteq G$ with $G / N \in \mathcal{F}$ contains
$G^{\mathcal{F}}$. -/
theorem classResidual_le_of_normal {N : _root_.Subgroup G} [hN : N.Normal] (hQ : ℱ (G ⧸ N)) :
    classResidual ℱ G ≤ N :=
  sInf_le ⟨hN, hQ⟩

/-- For any `PaperLib.Group.IsGroupClass ℱ` and finite group $G$, the quotient
$G / G^{\mathcal{F}}$ lies in $\mathcal{F}$. -/
theorem classResidual_mem (hℱ : PaperLib.Group.IsGroupClass ℱ) :
    ℱ (G ⧸ classResidual ℱ G) := by
  classical
  let S : Set (_root_.Subgroup G) := {N : _root_.Subgroup G | ∃ _ : N.Normal, ℱ (G ⧸ N)}
  have htop_sub : Subsingleton (G ⧸ (⊤ : _root_.Subgroup G)) :=
    ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (⊤ : _root_.Subgroup G) a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (⊤ : _root_.Subgroup G) b
      exact QuotientGroup.eq.mpr trivial⟩
  have htop : (⊤ : _root_.Subgroup G) ∈ S :=
    ⟨inferInstance, hℱ.of_subsingleton (G ⧸ (⊤ : _root_.Subgroup G))⟩
  have hfin : S.Finite := Set.toFinite S
  suffices h : ∀ (T : Finset (_root_.Subgroup G)), (↑T : Set (_root_.Subgroup G)) ⊆ S →
      ∃ inst : (T.inf id).Normal, ℱ (G ⧸ T.inf id) by
    obtain ⟨inst, hmem⟩ := h hfin.toFinset (fun K hK ↦ hfin.mem_toFinset.mp hK)
    have heq : hfin.toFinset.inf id = classResidual ℱ G := by
      rw [classResidual_def]
      exact (Finset.inf_id_eq_sInf hfin.toFinset).trans (congrArg sInf hfin.coe_toFinset)
    let e : (G ⧸ hfin.toFinset.inf id) ≃* (G ⧸ classResidual ℱ G) :=
      @QuotientGroup.quotientMulEquivOfEq G _ _ _ inst inferInstance heq
    exact hℱ.of_mulEquiv e hmem
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨inst, hmem⟩ := htop
    exact ⟨inst, hmem⟩
  | @insert M T _hMT ih =>
    intro hsub
    obtain ⟨hMnorm, hMℱ⟩ := hsub (Finset.mem_insert_self M T)
    obtain ⟨hTnorm, hTℱ⟩ := ih (fun K hK ↦ hsub (Finset.mem_insert_of_mem hK))
    have hInorm : ((insert M T).inf id).Normal := by
      rw [Finset.inf_insert]
      exact @_root_.Subgroup.normal_inf_normal G _ M (T.inf id) hMnorm hTnorm
    refine ⟨hInorm, ?_⟩
    have hinf :=
      @PaperLib.Group.IsGroupClass.quotient_inf ℱ hℱ G _ _ M (T.inf id) hMnorm hTnorm hMℱ hTℱ
    have heq_ins : M ⊓ T.inf id = (insert M T).inf id :=
      (Finset.inf_insert (f := id) (b := M) (s := T)).symm
    let e : (G ⧸ (M ⊓ T.inf id)) ≃* (G ⧸ (insert M T).inf id) :=
      @QuotientGroup.quotientMulEquivOfEq G _ _ _
        (@_root_.Subgroup.normal_inf_normal G _ M (T.inf id) hMnorm hTnorm) hInorm heq_ins
    exact hℱ.of_mulEquiv e hinf

/-- Uniqueness characterization of `PaperLib.Subgroup.classResidual` as the minimal normal subgroup
with quotient in `ℱ`. -/
theorem eq_classResidual_iff (hℱ : PaperLib.Group.IsGroupClass ℱ) {R : _root_.Subgroup G} :
    R = classResidual ℱ G ↔
      (∃ _ : R.Normal, ℱ (G ⧸ R)) ∧
        ∀ (N : _root_.Subgroup G) [N.Normal], ℱ (G ⧸ N) → R ≤ N := by
  constructor
  · rintro rfl
    exact ⟨⟨inferInstance, classResidual_mem hℱ⟩, fun N _ hN ↦ classResidual_le_of_normal hN⟩
  · rintro ⟨⟨hRnorm, hRℱ⟩, hmin⟩
    exact le_antisymm (hmin (classResidual ℱ G) (classResidual_mem hℱ))
      (@classResidual_le_of_normal ℱ G _ _ R hRnorm hRℱ)

/-- Existence and uniqueness of the $\mathcal{F}$-residual $G^{\mathcal{F}}$ of a finite group $G$:
there exists a unique subgroup $R \le G$ that is normal with $G / R \in \mathcal{F}$ and is
contained in every normal subgroup $N \trianglelefteq G$ with $G / N \in \mathcal{F}$. -/
theorem existsUnique_classResidual (hℱ : PaperLib.Group.IsGroupClass ℱ) :
    ∃! R : _root_.Subgroup G,
      (∃ _ : R.Normal, ℱ (G ⧸ R)) ∧
        ∀ (N : _root_.Subgroup G) [N.Normal], ℱ (G ⧸ N) → R ≤ N :=
  ⟨classResidual ℱ G, (eq_classResidual_iff hℱ).mp rfl,
    fun _ hR ↦ (eq_classResidual_iff hℱ).mpr hR⟩

/-- In a finite group $G$, $G^{\mathcal{F}} = \bot$ if and only if $G \in \mathcal{F}$. -/
@[simp, grind =]
theorem classResidual_eq_bot_iff (hℱ : PaperLib.Group.IsGroupClass ℱ) :
    classResidual ℱ G = ⊥ ↔ ℱ G := by
  constructor
  · intro hbot
    have hQ : ℱ (G ⧸ classResidual ℱ G) := classResidual_mem hℱ
    let e : (G ⧸ classResidual ℱ G) ≃* G :=
      (QuotientGroup.quotientMulEquivOfEq hbot).trans (QuotientGroup.quotientBot (G := G))
    exact hℱ.of_mulEquiv e hQ
  · intro hG
    rw [← le_bot_iff]
    exact classResidual_le_of_normal
      (hℱ.of_mulEquiv (QuotientGroup.quotientBot (G := G)).symm hG)

/-- Functoriality of `PaperLib.Subgroup.classResidual` under group homomorphisms $f : H \to^* G$:
$(H^{\mathcal{F}}).\mathrm{map}(f) \le G^{\mathcal{F}}$. -/
theorem map_classResidual_le (hℱ : PaperLib.Group.IsGroupClass ℱ) {H : Type u} [Group H]
    [Finite H] (f : H →* G) :
    (classResidual ℱ H).map f ≤ classResidual ℱ G := by
  rw [map_le_iff_le_comap]
  have hnorm : ((classResidual ℱ G).comap f).Normal :=
    ⟨fun x hx y ↦ by
      simp only [_root_.Subgroup.mem_comap, map_mul, map_inv]
      exact (instNormalClassResidual ℱ G).conj_mem (f x) hx (f y)⟩
  exact @classResidual_le_of_normal ℱ H _ _ _ hnorm
    (hℱ.quotient_comap (classResidual_mem hℱ) f)

/-- Isomorphism transport of `PaperLib.Subgroup.classResidual`: any group isomorphism
$e : G \simeq^* G'$ maps $G^{\mathcal{F}}$ onto $G'^{\mathcal{F}}$. -/
theorem map_classResidual_mulEquiv (hℱ : PaperLib.Group.IsGroupClass ℱ) {G' : Type u} [Group G']
    [Finite G'] (e : G ≃* G') :
    (classResidual ℱ G).map e.toMonoidHom = classResidual ℱ G' := by
  apply le_antisymm (map_classResidual_le hℱ e.toMonoidHom)
  intro y hy
  have hx : e.symm y ∈ classResidual ℱ G :=
    map_classResidual_le hℱ e.symm.toMonoidHom ⟨y, hy, rfl⟩
  exact ⟨e.symm y, hx, e.apply_symm_apply y⟩

/-- The $\mathcal{F}$-residual $G^{\mathcal{F}}$ is a characteristic subgroup of $G$. -/
theorem characteristic_classResidual (hℱ : PaperLib.Group.IsGroupClass ℱ) :
    (classResidual ℱ G).Characteristic :=
  characteristic_iff_map_eq.mpr fun φ ↦ map_classResidual_mulEquiv hℱ φ

/-- If $H \le G$ and $N \trianglelefteq G$ with $G / N \in \mathcal{F}$, then
$(H^{\mathcal{F}}).\mathrm{map}(H.\mathrm{subtype}) \le N$. -/
theorem map_classResidual_subtype_le_of_normal (hℱ : PaperLib.Group.IsGroupClass ℱ)
    (H : _root_.Subgroup G) {N : _root_.Subgroup G} [N.Normal] (hN : ℱ (G ⧸ N)) :
    (classResidual ℱ H).map H.subtype ≤ N :=
  (map_classResidual_le hℱ H.subtype).trans (classResidual_le_of_normal hN)

/-- **Idempotence of the $\mathcal{F}$-residual**: for any `PaperLib.Group.IsGroupClass ℱ` and
finite group $G$, the $\mathcal{F}$-residual of $G^{\mathcal{F}}$ is the whole of
$G^{\mathcal{F}}$, i.e., `classResidual ℱ ↥(classResidual ℱ G) = ⊤`. -/
@[simp, grind =]
theorem classResidual_idem (hℱ : PaperLib.Group.IsGroupClass ℱ) :
    classResidual ℱ ↥(classResidual ℱ G) = ⊤ := by
  let N : _root_.Subgroup G := classResidual ℱ G
  let K : _root_.Subgroup N := classResidual ℱ N
  have hKmap : ∀ α : N ≃* N, K.map α.toMonoidHom = K :=
    fun α ↦ map_classResidual_mulEquiv hℱ α
  let M : _root_.Subgroup G := K.map N.subtype
  have hMN : M ≤ N := _root_.Subgroup.map_subtype_le K
  have hMnorm : M.Normal := by
    refine ⟨fun m hm g ↦ ?_⟩
    rcases hm with ⟨k, hk, rfl⟩
    let α : N ≃* N := MulAut.conjNormal g
    have hk' : α k ∈ K := by
      rw [← hKmap α]
      exact ⟨k, hk, rfl⟩
    exact ⟨α k, hk', rfl⟩
  have hsub : M.subgroupOf N = K := by
    ext ⟨x, hx⟩
    simp only [M, _root_.Subgroup.mem_subgroupOf, _root_.Subgroup.mem_map, N.coe_subtype,
      Subtype.exists]
    exact ⟨fun ⟨y, _hy, hk, hyx⟩ ↦ by subst hyx; exact hk, fun hk ↦ ⟨x, hx, hk, rfl⟩⟩
  have : M.Normal := hMnorm
  let Q1 := N.map (QuotientGroup.mk' M)
  have hNM_norm : Q1.Normal := QuotientGroup.map_normal M N
  let φ : N →* ↥Q1 :=
    { toFun := fun x ↦ ⟨QuotientGroup.mk' M x.1, x.1, x.2, rfl⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
  have hφsurj : Function.Surjective φ := by
    rintro ⟨_, g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  have hφker : φ.ker = K := by
    ext ⟨x, hx⟩
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change (QuotientGroup.mk' M x = 1) ↔ (⟨x, hx⟩ : N) ∈ K
    rw [QuotientGroup.coe_mk', QuotientGroup.eq_one_iff, ← hsub]
    rfl
  let e1 : (N ⧸ K) ≃* ↥Q1 :=
    (QuotientGroup.quotientMulEquivOfEq hφker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφsurj)
  have h1 : ℱ ↥Q1 := hℱ.of_mulEquiv e1 (classResidual_mem hℱ)
  let θ : G →* (G ⧸ M) ⧸ Q1 := (QuotientGroup.mk' Q1).comp (QuotientGroup.mk' M)
  have hθsurj : Function.Surjective θ :=
    (QuotientGroup.mk'_surjective Q1).comp (QuotientGroup.mk'_surjective M)
  have hθker : θ.ker = N := by
    ext g
    change QuotientGroup.mk' Q1 (QuotientGroup.mk' M g) = 1 ↔ g ∈ N
    rw [QuotientGroup.coe_mk', QuotientGroup.eq_one_iff]
    constructor
    · intro hmem
      rcases hmem with ⟨x, hx, hxeq⟩
      have hgm : x⁻¹ * g ∈ M := by
        apply QuotientGroup.eq.mp
        simpa only [QuotientGroup.coe_mk'] using hxeq
      have hprod := N.mul_mem hx (hMN hgm)
      rwa [mul_inv_cancel_left] at hprod
    · intro hg
      exact ⟨g, hg, rfl⟩
  let e2 : (G ⧸ N) ≃* ((G ⧸ M) ⧸ Q1) :=
    (QuotientGroup.quotientMulEquivOfEq hθker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective θ hθsurj)
  have h2 : ℱ ((G ⧸ M) ⧸ Q1) := hℱ.of_mulEquiv e2 (classResidual_mem hℱ)
  have hGM : ℱ (G ⧸ M) := hℱ.extension Q1 h1 h2
  have hMeqN : M = N := le_antisymm hMN (classResidual_le_of_normal hGM)
  rw [eq_top_iff]
  intro x _
  change x ∈ K
  rw [← hsub, _root_.Subgroup.mem_subgroupOf, hMeqN]
  exact x.2

/-- Pushing $(G^{\mathcal{F}})^{\mathcal{F}}$ into $G$ yields $G^{\mathcal{F}}$ itself. -/
theorem map_classResidual_classResidual (hℱ : PaperLib.Group.IsGroupClass ℱ) :
    (classResidual ℱ ↥(classResidual ℱ G)).map (classResidual ℱ G).subtype =
      classResidual ℱ G := by
  have hidem := classResidual_idem (ℱ := ℱ) (G := G) hℱ
  change (classResidual ℱ ↥(classResidual ℱ G)).map (classResidual ℱ G).subtype = _
  rw [hidem]
  ext g
  simp

/-- If $H \le G$ satisfies $G^{\mathcal{F}} \le H$, then $H^{\mathcal{F}}$ pushed into $G$ equals
$G^{\mathcal{F}}$. -/
theorem map_classResidual_eq_of_classResidual_le (hℱ : PaperLib.Group.IsGroupClass ℱ)
    {H : _root_.Subgroup G} (hNH : classResidual ℱ G ≤ H) :
    (classResidual ℱ H).map H.subtype = classResidual ℱ G := by
  let N := classResidual ℱ G
  apply le_antisymm (map_classResidual_le hℱ H.subtype)
  let ι : N →* H := _root_.Subgroup.inclusion hNH
  have h1 : (classResidual ℱ N).map ι ≤ classResidual ℱ H := map_classResidual_le hℱ ι
  have hidem : classResidual ℱ N = ⊤ := classResidual_idem hℱ
  rw [hidem] at h1
  intro g hg
  have hgH : (⟨g, hNH hg⟩ : H) ∈ classResidual ℱ H := h1 ⟨⟨g, hg⟩, trivial, rfl⟩
  exact ⟨⟨g, hNH hg⟩, hgH, rfl⟩

end ClassResidual

/-- On finite groups, `PaperLib.Subgroup.classResidual` applied to the restriction of an ambient
`PaperLib.GroupClass` coincides with `PaperLib.formationResidual`. -/
@[simp] theorem classResidual_groupClass_eq_formationResidual (ℭ : PaperLib.GroupClass.{u})
    (G : Type u) [Group G] [Finite G] :
    classResidual (fun H _ _ ↦ ℭ H) G = PaperLib.formationResidual ℭ G := by
  ext g
  simp only [classResidual_def, _root_.Subgroup.mem_sInf, Set.mem_ofPred_eq, forall_exists_index,
    PaperLib.mem_formationResidual_iff]

/-- The *solvable residual* of a finite group $G$, specialized from
`PaperLib.Subgroup.classResidual` at `Group.IsSolvable`. -/
noncomputable abbrev solvableResidual (G : Type u) [Group G] [Finite G] :
    _root_.Subgroup G :=
  classResidual (fun H _ _ ↦ _root_.Group.IsSolvable H) G

/-- The solvable residual $N = G^{\mathrm{solv}}$ of any finite group $G$ is perfect:
`commutator ↥(solvableResidual G) = ⊤`. -/
theorem commutator_solvableResidual_eq_top {G : Type u} [Group G] [Finite G] :
    _root_.commutator ↥(solvableResidual G) = ⊤ := by
  let N := solvableResidual G
  have hcomm : IsMulCommutative (↥N ⧸ _root_.commutator ↥N) :=
    Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
  have hsolv : _root_.Group.IsSolvable (↥N ⧸ _root_.commutator ↥N) := by
    refine ⟨⟨1, ?_⟩⟩
    rw [_root_.Subgroup.derivedSeries_succ, _root_.Subgroup.derivedSeries_zero,
      _root_.Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _ y _
    exact mul_comm y x
  have hle : solvableResidual ↥N ≤ _root_.commutator ↥N :=
    classResidual_le_of_normal hsolv
  have hidem : solvableResidual ↥N = ⊤ := classResidual_idem PaperLib.Group.isGroupClass_isSolvable
  rw [hidem] at hle
  exact top_unique hle

end Subgroup

/-! ### 3. $\pi$-Separable and $\pi'$-Solvable Finite Groups -/

namespace Group

/-- A group $G$ is *$\pi$-separable* (`PaperLib.Group.IsPiSeparable π G`) if it belongs to the
smallest extension-closed class of groups generated by $\pi$-groups and $\pi'$-groups
(equivalently, $G$ admits a finite subnormal series whose factors are $\pi$-groups or
$\pi'$-groups). -/
inductive IsPiSeparable (π : Set ℕ) : ∀ (G : Type u) [Group G], Prop
  | of_isPiGroup {G : Type u} [Group G] : _root_.IsPiGroup π G → IsPiSeparable π G
  | of_isPiGroup_compl {G : Type u} [Group G] : _root_.IsPiGroup πᶜ G → IsPiSeparable π G
  | extension {G : Type u} [Group G] (N : _root_.Subgroup G) [N.Normal] :
      IsPiSeparable π N → IsPiSeparable π (G ⧸ N) → IsPiSeparable π G

/-- Symmetry of $\pi$-separability under complementing the prime set $\pi$. -/
theorem isPiSeparable_compl_iff {π : Set ℕ} {G : Type u} [Group G] :
    IsPiSeparable πᶜ G ↔ IsPiSeparable π G := by
  constructor <;> intro h <;> induction h with
  | of_isPiGroup h1 => exact IsPiSeparable.of_isPiGroup_compl (by simpa using h1)
  | of_isPiGroup_compl h2 => exact IsPiSeparable.of_isPiGroup (by simpa using h2)
  | extension N _ _ ihN ihQ => exact IsPiSeparable.extension N ihN ihQ

/-- Pullback of $\pi$-separability along an injective group homomorphism. -/
theorem IsPiSeparable.comap_hom {π : Set ℕ} {G : Type u} {H : Type u} [Group G] [Group H]
    (hH : IsPiSeparable π H) (f : G →* H) (hf : Function.Injective f) :
    IsPiSeparable π G := by
  induction hH generalizing G with
  | of_isPiGroup h1 => exact IsPiSeparable.of_isPiGroup (h1.of_injective f hf)
  | of_isPiGroup_compl h2 => exact IsPiSeparable.of_isPiGroup_compl (h2.of_injective f hf)
  | @extension K _ N _ _ _ ihN ihQ =>
    let ψ : G →* K ⧸ N := (QuotientGroup.mk' N).comp f
    have hker : ψ.ker = N.comap f := by
      ext g
      simp [ψ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
    have hnorm : (N.comap f).Normal := by rw [← hker]; infer_instance
    let fN : ↥(N.comap f) →* ↥N :=
      { toFun := fun x ↦ ⟨f x.1, x.2⟩
        map_one' := Subtype.ext (map_one f)
        map_mul' := fun x y ↦ Subtype.ext (map_mul f x.1 y.1) }
    have hfN : Function.Injective fN := fun x y hxy ↦
      Subtype.ext (hf (congrArg Subtype.val hxy))
    let qG : G ⧸ N.comap f →* K ⧸ N :=
      (@QuotientGroup.quotientMulEquivOfEq _ _ _ _ hnorm _ hker.symm).toMonoidHom |>
        (ψ.range.subtype.comp <| (QuotientGroup.quotientKerEquivRange ψ).toMonoidHom.comp ·)
    have hqG : Function.Injective qG :=
      ψ.range.subtype_injective.comp
        ((QuotientGroup.quotientKerEquivRange ψ).injective.comp
          (@QuotientGroup.quotientMulEquivOfEq _ _ _ _ hnorm _ hker.symm).injective)
    exact @IsPiSeparable.extension π G _ (N.comap f) hnorm (ihN fN hfN) (ihQ qG hqG)

/-- Subgroup closure of `PaperLib.Group.IsPiSeparable`. -/
theorem IsPiSeparable.subgroup {π : Set ℕ} {G : Type u} [Group G]
    (hG : IsPiSeparable π G) (K : _root_.Subgroup G) : IsPiSeparable π K :=
  hG.comap_hom K.subtype K.subtype_injective

/-- Pushforward of `PaperLib.Group.IsPiSeparable` along a surjective group homomorphism. -/
theorem IsPiSeparable.of_surjective {π : Set ℕ} {G H : Type u} [Group G] [Group H]
    (hG : IsPiSeparable π G) (f : G →* H) (hf : Function.Surjective f) :
    IsPiSeparable π H := by
  induction hG generalizing H with
  | of_isPiGroup h1 => exact IsPiSeparable.of_isPiGroup (h1.of_surjective f hf)
  | of_isPiGroup_compl h2 => exact IsPiSeparable.of_isPiGroup_compl (h2.of_surjective f hf)
  | @extension K _ N _ _ _ ihN ihQ =>
    have hMnorm : (N.map f).Normal := _root_.Subgroup.Normal.map inferInstance f hf
    let fN : ↥N →* ↥(N.map f) :=
      { toFun := fun x ↦ ⟨f x.1, x.1, x.2, rfl⟩
        map_one' := Subtype.ext (map_one f)
        map_mul' := fun x y ↦ Subtype.ext (map_mul f x.1 y.1) }
    have hfN : Function.Surjective fN := by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have : (N.map f).Normal := hMnorm
    let θ : K ⧸ N →* H ⧸ N.map f :=
      QuotientGroup.lift N ((QuotientGroup.mk' (N.map f)).comp f) fun x hx ↦
        (QuotientGroup.eq_one_iff _).mpr ⟨x, hx, rfl⟩
    have hθ : Function.Surjective θ := fun q ↦ by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (N.map f) q
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨QuotientGroup.mk' N x, rfl⟩
    exact IsPiSeparable.extension (N.map f) (ihN fN hfN) (ihQ θ hθ)

/-- Quotient closure of `PaperLib.Group.IsPiSeparable`. -/
theorem IsPiSeparable.quotient {π : Set ℕ} {G : Type u} [Group G]
    (hG : IsPiSeparable π G) (N : _root_.Subgroup G) [N.Normal] :
    IsPiSeparable π (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Finite $\pi$-separable groups form a `PaperLib.Group.IsGroupClass`. -/
theorem isGroupClass_isPiSeparable (π : Set ℕ) :
    IsGroupClass.{u} (fun H _ _ ↦ IsPiSeparable π H) :=
  ⟨IsPiSeparable.of_isPiGroup (_root_.IsPiGroup.of_subsingleton π (ULift.{u} PUnit)),
    fun e ↦ ⟨fun h ↦ h.comap_hom e.symm.toMonoidHom e.symm.injective,
      fun h ↦ h.comap_hom e.toMonoidHom e.injective⟩,
    fun hH K ↦ hH.subgroup K,
    fun N _ hN hQ ↦ IsPiSeparable.extension N hN hQ⟩

/-- Every finite solvable group is $\pi$-separable for every set $\pi \subseteq \mathbb{N}$. -/
theorem IsSolvable.isPiSeparable (π : Set ℕ) {G : Type u} [Group G] [Finite G]
    [_root_.Group.IsSolvable G] : IsPiSeparable π G := by
  suffices h : ∀ (n : ℕ) (H : Type u) [Group H] [Finite H] [_root_.Group.IsSolvable H],
      Nat.card H = n → IsPiSeparable π H from h (Nat.card G) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ _ hcard
    rcases subsingleton_or_nontrivial H with _ | _
    · exact IsPiSeparable.of_isPiGroup (_root_.IsPiGroup.of_subsingleton π H)
    · obtain ⟨M, hMnorm, hp⟩ := _root_.Group.IsSolvable.exists_normal_index_prime H
      have : M.Normal := hMnorm
      have hMcard_lt : Nat.card M < n := by
        have hmul : Nat.card M * M.index = n := hcard ▸ _root_.Subgroup.card_mul_index M
        have hpos : 0 < Nat.card M := Nat.card_pos
        have hp1 : 1 < M.index := hp.one_lt
        nlinarith
      have hMsep : IsPiSeparable π M := ih (Nat.card M) hMcard_lt M rfl
      have hQcard : Nat.card (H ⧸ M) = M.index := (_root_.Subgroup.index_eq_card M).symm
      have : Fact M.index.Prime := ⟨hp⟩
      have hQp : IsPGroup M.index (H ⧸ M) :=
        IsPGroup.of_card (by rw [hQcard, pow_one])
      have hQsep : IsPiSeparable π (H ⧸ M) := by
        by_cases hmem : M.index ∈ π
        · exact IsPiSeparable.of_isPiGroup ((isPiGroup_singleton_iff_isPGroup.mpr hQp).mono
            (Set.singleton_subset_iff.mpr hmem))
        · exact IsPiSeparable.of_isPiGroup_compl ((isPiGroup_singleton_iff_isPGroup.mpr hQp).mono
            (Set.singleton_subset_iff.mpr hmem))
      exact IsPiSeparable.extension M hMsep hQsep

/-- A nontrivial finite $\pi$-separable group has either $O_\pi(G) \ne \bot$ or
$O_{\pi'}(G) \ne \bot$. -/
theorem IsPiSeparable.piCore_ne_bot_or_piCore_compl_ne_bot {π : Set ℕ} {G : Type u} [Group G]
    [Finite G] [Nontrivial G] (hG : IsPiSeparable π G) :
    _root_.Subgroup.piCore π G ≠ ⊥ ∨ _root_.Subgroup.piCore πᶜ G ≠ ⊥ := by
  suffices ∀ {H : Type u} [Group H], IsPiSeparable π H → Finite H → Nontrivial H →
      _root_.Subgroup.piCore π H ≠ ⊥ ∨ _root_.Subgroup.piCore πᶜ H ≠ ⊥ from
    this hG ‹_› ‹_›
  intro H _ hsep
  induction hsep with
  | @of_isPiGroup H _ h1 =>
    intro hfin hnt
    left
    have htop : (⊤ : _root_.Subgroup H) ≤ _root_.Subgroup.piCore π H :=
      _root_.Subgroup.le_piCore_iff_of_normal.mpr (h1.to_subgroup ⊤)
    intro hbot
    obtain ⟨x, y, hxy⟩ := hnt
    have hx : x ∈ (⊥ : _root_.Subgroup H) := hbot ▸ htop trivial
    have hy : y ∈ (⊥ : _root_.Subgroup H) := hbot ▸ htop trivial
    exact hxy ((_root_.Subgroup.mem_bot.mp hx).trans (_root_.Subgroup.mem_bot.mp hy).symm)
  | @of_isPiGroup_compl H _ h2 =>
    intro hfin hnt
    right
    have htop : (⊤ : _root_.Subgroup H) ≤ _root_.Subgroup.piCore πᶜ H :=
      _root_.Subgroup.le_piCore_iff_of_normal.mpr (h2.to_subgroup ⊤)
    intro hbot
    obtain ⟨x, y, hxy⟩ := hnt
    have hx : x ∈ (⊥ : _root_.Subgroup H) := hbot ▸ htop trivial
    have hy : y ∈ (⊥ : _root_.Subgroup H) := hbot ▸ htop trivial
    exact hxy ((_root_.Subgroup.mem_bot.mp hx).trans (_root_.Subgroup.mem_bot.mp hy).symm)
  | @extension H _ N _ _hN _hQ ihN ihQ =>
    intro hfin hnt
    by_cases hNbot : N = ⊥
    · let e : (H ⧸ N) ≃* H :=
        (QuotientGroup.quotientMulEquivOfEq hNbot).trans (QuotientGroup.quotientBot (G := H))
      have hQfin : Finite (H ⧸ N) := Finite.of_equiv H e.symm.toEquiv
      have hQnt : Nontrivial (H ⧸ N) := @Equiv.nontrivial _ _ e.toEquiv hnt
      rcases ihQ hQfin hQnt with h1 | h2
      · left
        intro hb
        exact h1 (by rw [← e.symm.map_piCore π, hb, _root_.Subgroup.map_bot])
      · right
        intro hb
        exact h2 (by rw [← e.symm.map_piCore πᶜ, hb, _root_.Subgroup.map_bot])
    · obtain ⟨x, hxN, hx1⟩ : ∃ x ∈ N, x ≠ 1 := by
        by_contra hno
        push Not at hno
        exact hNbot (eq_bot_iff.mpr fun g hg ↦ hno g hg)
      have hNfin : Finite ↥N := inferInstance
      have hNnt : Nontrivial ↥N := ⟨⟨⟨x, hxN⟩, 1, fun h ↦ hx1 (congrArg Subtype.val h)⟩⟩
      have push_core : ∀ (σ : Set ℕ),
          _root_.Subgroup.piCore σ ↥N ≠ ⊥ → _root_.Subgroup.piCore σ H ≠ ⊥ := by
        intro σ hne
        let K := (_root_.Subgroup.piCore σ ↥N).map N.subtype
        have hKnorm : K.Normal := by
          refine ⟨fun k hk g ↦ ?_⟩
          rcases hk with ⟨y, hy, rfl⟩
          let α : ↥N ≃* ↥N := MulAut.conjNormal g
          have hy' : α y ∈ _root_.Subgroup.piCore σ ↥N := by
            rw [← α.map_piCore σ]
            exact ⟨y, hy, rfl⟩
          exact ⟨α y, hy', rfl⟩
        have hKpi : IsPiGroup σ ↥K :=
          (_root_.Subgroup.isPiGroup_piCore σ ↥N).of_equiv
            (_root_.Subgroup.equivMapOfInjective _ N.subtype N.subtype_injective)
        have hKle : K ≤ _root_.Subgroup.piCore σ H :=
          (@_root_.Subgroup.le_piCore_iff_of_normal σ H _ _ K hKnorm).mpr hKpi
        intro hbot
        apply hne
        rw [eq_bot_iff]
        intro y hy
        have hyK : (y : H) ∈ K := ⟨y, hy, rfl⟩
        exact Subtype.ext (_root_.Subgroup.mem_bot.mp (hbot ▸ hKle hyK))
      exact (ihN hNfin hNnt).imp (push_core π) (push_core πᶜ)

/-- Non-tautology witness for `PaperLib.Group.IsPiSeparable`: the simple group
`alternatingGroup (Fin 5)` is nontrivial and is not $\{2\}$-separable. -/
theorem not_isPiSeparable_two_alternatingGroup_fin_five :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      ¬ IsPiSeparable ({2} : Set ℕ) (alternatingGroup (Fin 5)) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hcard : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have hmul : Nat.card (alternatingGroup (Fin 5)) * 2 = Nat.card (Equiv.Perm (Fin 5)) := by
      have hidx : (alternatingGroup (Fin 5)).index = 2 := alternatingGroup.index_eq_two
      rw [← hidx, _root_.Subgroup.card_mul_index]
    have hperm : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    omega
  have h5 : 5 ≤ Nat.card (Fin 5) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup h5
  rcases h.piCore_ne_bot_or_piCore_compl_ne_bot with h1 | h2
  · have htop : _root_.Subgroup.piCore ({2} : Set ℕ) (alternatingGroup (Fin 5)) = ⊤ :=
      (hsimple.eq_bot_or_eq_top_of_normal _).resolve_left h1
    have hpi : IsPiGroup ({2} : Set ℕ) (alternatingGroup (Fin 5)) := by
      have := _root_.Subgroup.isPiGroup_piCore ({2} : Set ℕ) (alternatingGroup (Fin 5))
      rw [htop] at this
      exact this.of_equiv _root_.Subgroup.topEquiv
    have hmem3 : 3 ∈ ({2} : Set ℕ) :=
      (isPiGroup_iff_prime_dvd_card.mp hpi) 3 (by decide) (by rw [hcard]; decide)
    simp at hmem3
  · have htop : _root_.Subgroup.piCore ({2}ᶜ : Set ℕ) (alternatingGroup (Fin 5)) = ⊤ :=
      (hsimple.eq_bot_or_eq_top_of_normal _).resolve_left h2
    have hpi : IsPiGroup ({2}ᶜ : Set ℕ) (alternatingGroup (Fin 5)) := by
      have := _root_.Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) (alternatingGroup (Fin 5))
      rw [htop] at this
      exact this.of_equiv _root_.Subgroup.topEquiv
    have hmem2 : 2 ∈ ({2}ᶜ : Set ℕ) :=
      (isPiGroup_iff_prime_dvd_card.mp hpi) 2 (by decide) (by rw [hcard]; decide)
    simp at hmem2

/-- A group $G$ is *$\pi'$-solvable* (`PaperLib.Group.IsPiPrimeSolvable π G`) if $G$ is
$\pi$-separable and every $\pi'$-section $H / N$ of $G$ ($H \le G$, $N \trianglelefteq H$, $H / N$ a
$\pi'$-group) is solvable. -/
def IsPiPrimeSolvable (π : Set ℕ) (G : Type u) [Group G] : Prop :=
  IsPiSeparable π G ∧
    ∀ (H : _root_.Subgroup G) (N : _root_.Subgroup H) [N.Normal],
      IsPiGroup πᶜ (↥H ⧸ N) → _root_.Group.IsSolvable (↥H ⧸ N)

/-- Definitional expansion of `PaperLib.Group.IsPiPrimeSolvable`. -/
theorem isPiPrimeSolvable_def (π : Set ℕ) (G : Type u) [Group G] :
    IsPiPrimeSolvable π G =
      (IsPiSeparable π G ∧
        ∀ (H : _root_.Subgroup G) (N : _root_.Subgroup H) [N.Normal],
          IsPiGroup πᶜ (↥H ⧸ N) → _root_.Group.IsSolvable (↥H ⧸ N)) := by
  rfl

/-- Logical characterization of `PaperLib.Group.IsPiPrimeSolvable`. -/
@[grind =]
theorem isPiPrimeSolvable_iff (π : Set ℕ) (G : Type u) [Group G] :
    IsPiPrimeSolvable π G ↔
      IsPiSeparable π G ∧
        ∀ (H : _root_.Subgroup G) (N : _root_.Subgroup H) [N.Normal],
          IsPiGroup πᶜ (↥H ⧸ N) → _root_.Group.IsSolvable (↥H ⧸ N) :=
  Iff.rfl

/-- Every finite solvable group is $\pi'$-solvable for every set $\pi \subseteq \mathbb{N}$. -/
theorem IsSolvable.isPiPrimeSolvable (π : Set ℕ) {G : Type u} [Group G] [Finite G]
    [_root_.Group.IsSolvable G] : IsPiPrimeSolvable π G :=
  ⟨IsSolvable.isPiSeparable π, fun _ _ _ _ ↦ inferInstance⟩

/-- Pullback of `PaperLib.Group.IsPiPrimeSolvable` along an injective group homomorphism. -/
theorem IsPiPrimeSolvable.comap_hom {π : Set ℕ} {G H : Type u} [Group G] [Group H]
    (hH : IsPiPrimeSolvable π H) (f : G →* H) (hf : Function.Injective f) :
    IsPiPrimeSolvable π G := by
  refine ⟨hH.1.comap_hom f hf, fun K N hN hπ' ↦ ?_⟩
  let eK : ↥K ≃* ↥(K.map f) := _root_.Subgroup.equivMapOfInjective K f hf
  have hNmap : (N.map eK.toMonoidHom).Normal :=
    _root_.Subgroup.Normal.map hN eK.toMonoidHom eK.surjective
  have : (N.map eK.toMonoidHom).Normal := hNmap
  let eQ : (↥K ⧸ N) ≃* (↥(K.map f) ⧸ N.map eK.toMonoidHom) :=
    QuotientGroup.congr N (N.map eK.toMonoidHom) eK rfl
  exact eQ.symm.isSolvable_congr.mp (hH.2 (K.map f) (N.map eK.toMonoidHom) (hπ'.of_equiv eQ))

/-- Subgroup closure of `PaperLib.Group.IsPiPrimeSolvable`. -/
theorem IsPiPrimeSolvable.subgroup {π : Set ℕ} {G : Type u} [Group G]
    (hG : IsPiPrimeSolvable π G) (K : _root_.Subgroup G) : IsPiPrimeSolvable π K :=
  hG.comap_hom K.subtype K.subtype_injective

/-- Quotient closure of `PaperLib.Group.IsPiPrimeSolvable`. -/
theorem IsPiPrimeSolvable.quotient {π : Set ℕ} {G : Type u} [Group G]
    (hG : IsPiPrimeSolvable π G) (M : _root_.Subgroup G) [M.Normal] :
    IsPiPrimeSolvable π (G ⧸ M) := by
  refine ⟨hG.1.quotient M, fun H N _ hπ' ↦ ?_⟩
  let K : _root_.Subgroup G := H.comap (QuotientGroup.mk' M)
  let qK : ↥K →* ↥H :=
    { toFun := fun x ↦ ⟨QuotientGroup.mk' M x.1, x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
  have hqK_surj : Function.Surjective qK := by
    rintro ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M y
    exact ⟨⟨g, hy⟩, rfl⟩
  let θ : ↥K →* ↥H ⧸ N := (QuotientGroup.mk' N).comp qK
  have hθ_surj : Function.Surjective θ := (QuotientGroup.mk'_surjective N).comp hqK_surj
  let eQ : (↥K ⧸ θ.ker) ≃* (↥H ⧸ N) := QuotientGroup.quotientKerEquivOfSurjective θ hθ_surj
  exact eQ.isSolvable_congr.mp (hG.2 K θ.ker (hπ'.of_equiv eQ.symm))

/-- Every $\pi'$-group that satisfies `PaperLib.Group.IsPiPrimeSolvable π` is solvable. -/
theorem IsPiPrimeSolvable.isSolvable_of_isPiGroup_compl {π : Set ℕ} {G : Type u} [Group G]
    (hG : IsPiPrimeSolvable π G) (hπ' : IsPiGroup πᶜ G) : _root_.Group.IsSolvable G := by
  let e : (↥(⊤ : _root_.Subgroup G) ⧸ (⊥ : _root_.Subgroup ↥(⊤ : _root_.Subgroup G))) ≃* G :=
    (QuotientGroup.quotientBot (G := ↥(⊤ : _root_.Subgroup G))).trans _root_.Subgroup.topEquiv
  exact e.isSolvable_congr.mp (hG.2 ⊤ ⊥ (hπ'.of_equiv e.symm))

/-- For any prime $p$, a finite $\{p\}^c$-separable group ($p$-separable group) is automatically
$\{p\}^c$-prime-solvable, because every finite $p$-group is nilpotent and hence solvable. -/
theorem IsPiSeparable.isPiPrimeSolvable_compl_singleton {p : ℕ} [Fact p.Prime] {G : Type u}
    [Group G] [Finite G] (hG : IsPiSeparable ({p}ᶜ : Set ℕ) G) :
    IsPiPrimeSolvable ({p}ᶜ : Set ℕ) G := by
  refine ⟨hG, fun H N _ hp ↦ ?_⟩
  rw [compl_compl, isPiGroup_singleton_iff_isPGroup] at hp
  have : _root_.Group.IsNilpotent (↥H ⧸ N) := hp.isNilpotent
  infer_instance

/-- Every finite $\pi'$-solvable group is $\{p\}^c$-separable ($p$-separable) for every prime
$p \notin \pi$. -/
theorem IsPiPrimeSolvable.isPiSeparable_compl_singleton {π : Set ℕ} {G : Type u} [Group G]
    [Finite G] (hG : IsPiPrimeSolvable π G) {p : ℕ} (hpπ : p ∉ π) :
    IsPiSeparable ({p}ᶜ : Set ℕ) G := by
  suffices ∀ {H : Type u} [Group H], IsPiSeparable π H → Finite H →
      (∀ (K : _root_.Subgroup H) (N : _root_.Subgroup K) [N.Normal],
        IsPiGroup πᶜ (↥K ⧸ N) → _root_.Group.IsSolvable (↥K ⧸ N)) →
      IsPiSeparable ({p}ᶜ : Set ℕ) H from
    this hG.1 ‹_› hG.2
  intro H _ hsep
  induction hsep with
  | of_isPiGroup h1 =>
    intro _ _
    have hsub : π ⊆ ({p}ᶜ : Set ℕ) := fun q hq hqp ↦ hpπ (Set.mem_singleton_iff.mp hqp ▸ hq)
    exact IsPiSeparable.of_isPiGroup (h1.mono hsub)
  | @of_isPiGroup_compl H _ h2 =>
    intro hfin hsolv
    have : _root_.Group.IsSolvable H :=
      IsPiPrimeSolvable.isSolvable_of_isPiGroup_compl ⟨IsPiSeparable.of_isPiGroup_compl h2, hsolv⟩
        h2
    exact IsSolvable.isPiSeparable ({p}ᶜ : Set ℕ)
  | @extension H _ N _ hN hQ ihN ihQ =>
    intro hfin hsolv
    have hH : IsPiPrimeSolvable π H := ⟨IsPiSeparable.extension N hN hQ, hsolv⟩
    have hQfin : Finite (H ⧸ N) := inferInstance
    exact IsPiSeparable.extension N (ihN inferInstance (hH.subgroup N).2)
      (ihQ hQfin (hH.quotient N).2)

end Group

namespace IsPiGroup

/-- Every $\pi$-group is $\pi$-separable. -/
theorem isPiSeparable {π : Set ℕ} {G : Type u} [Group G] (hG : _root_.IsPiGroup π G) :
    Group.IsPiSeparable π G :=
  Group.IsPiSeparable.of_isPiGroup hG

/-- Every $\pi'$-group is $\pi$-separable. -/
theorem isPiSeparable_of_compl {π : Set ℕ} {G : Type u} [Group G]
    (hG : _root_.IsPiGroup πᶜ G) : Group.IsPiSeparable π G :=
  Group.IsPiSeparable.of_isPiGroup_compl hG

/-- Every $\pi$-group is $\pi'$-solvable (including non-solvable $\pi$-groups such as $A_5$ at
$\pi = \{2, 3, 5\}$), because every $\pi'$-section of a $\pi$-group is trivial. -/
theorem isPiPrimeSolvable {π : Set ℕ} {G : Type u} [Group G]
    (hG : _root_.IsPiGroup π G) : Group.IsPiPrimeSolvable π G := by
  refine ⟨isPiSeparable hG, fun H N _ hπ' ↦ ?_⟩
  have hπ : _root_.IsPiGroup π (↥H ⧸ N) := (hG.to_subgroup H).to_quotient N
  have : Subsingleton (↥H ⧸ N) := hπ.subsingleton_of_disjoint disjoint_compl_right hπ'
  infer_instance

end IsPiGroup

namespace MulEquiv

/-- Isomorphism invariance of `PaperLib.Group.IsPiSeparable`. -/
theorem isPiSeparable_congr {π : Set ℕ} {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) : Group.IsPiSeparable π G ↔ Group.IsPiSeparable π H :=
  ⟨fun h ↦ h.comap_hom e.symm.toMonoidHom e.symm.injective,
    fun h ↦ h.comap_hom e.toMonoidHom e.injective⟩

/-- Isomorphism invariance of `PaperLib.Group.IsPiPrimeSolvable`. -/
theorem isPiPrimeSolvable_congr {π : Set ℕ} {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) : Group.IsPiPrimeSolvable π G ↔ Group.IsPiPrimeSolvable π H :=
  ⟨fun h ↦ h.comap_hom e.symm.toMonoidHom e.symm.injective,
    fun h ↦ h.comap_hom e.toMonoidHom e.injective⟩

end MulEquiv

end PaperLib
