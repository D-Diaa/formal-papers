module

public import PaperLib.GroupTheory.Geometric.WreathProduct.Basic
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.GroupTheory.Presentation.FinitelyPresented.Lamplighter
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import PaperLib.GroupTheory.SubgroupGrowth.Polycyclic
public import PaperLib.GroupTheory.WreathProduct.KaloujnineKrasner.SemidirectWreathEmbedding
public import Mathlib.GroupTheory.Torsion

import PaperLib.GroupTheory.WreathProduct.Kaloujnine
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wreath Products, Kaloujnine–Krasner Embeddings, Baumslag's Criterion, and Lamplighter Growth
Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:
(1) restricted and unrestricted permutational wreath products (`restrictedWreathGroup`,
`unrestrictedWreathGroup`, `standardRestrictedWreathGroup`) and `restrictedToUnrestrictedHom`;
(2) Kaloujnine–Krasner universal extension embeddings, infinite-quotient non-factorization, and
iterated cyclic Sylow $p$-subgroups of $\mathrm{Sym}(\mathrm{Fin}(p^k))$ (class $p^{k - 1}$);
(3) exact derived length of solvable wreath products; (4) Baumslag's (1959) nilpotency criterion
with sharpness witnesses; and (5) presentation, non-finite presentability, exponential growth,
metabelianity, non-polycyclicity, and torsion of $(\mathbb{Z}/2\mathbb{Z}) \wr \mathbb{Z}$.
-/
public section
namespace GroupTheory.WagnerKazhdanWreath
universe u v w
/-! ### 1. Unrestricted and Restricted Permutational Wreath Product API -/
section WreathAPI
open SemidirectProduct RestrictedWreathProduct
/-- Restricted permutational wreath product `A ≀_X H := (⨁_{x ∈ X} A) ⋊ H`. -/
abbrev restrictedWreathGroup (A : Type u) (H : Type v) (X : Type w) [Group A] [Group H]
    [MulAction H X] := RestrictedWreathProduct A H X

/-- Unrestricted permutational wreath product `A Wr_X H := (X → A) ⋊ H`. -/
abbrev unrestrictedWreathGroup (A : Type u) (H : Type v) (X : Type w) [Group A] [Group H]
    [MulAction H X] := TauCeti.PermutationWreathProduct A H X

/-- Standard restricted wreath product `A ≀ H := A ≀_H H` under left multiplication. -/
abbrev standardRestrictedWreathGroup (A : Type u) (H : Type v) [Group A] [Group H] :=
  StandardRestrictedWreathProduct A H
variable {A : Type u} {H : Type v} {X : Type w} [Group A] [Group H] [MulAction H X]
theorem restrictedWreathGroup_mul_left_apply (w₁ w₂ : restrictedWreathGroup A H X) (x : X) :
    ((w₁ * w₂).left : X → A) x = (w₁.left : X → A) x * (w₂.left : X → A) (w₁.right⁻¹ • x) :=
  mul_left_apply w₁ w₂ x

theorem restrictedWreathGroup_mul_right (w₁ w₂ : restrictedWreathGroup A H X) :
    (w₁ * w₂).right = w₁.right * w₂.right := mul_right w₁ w₂

theorem restrictedWreathGroup_inv_left_apply (w : restrictedWreathGroup A H X) (x : X) :
    (w⁻¹.left : X → A) x = ((w.left : X → A) (w.right • x))⁻¹ := inv_left_apply w x

theorem restrictedWreathGroup_inv_right (w : restrictedWreathGroup A H X) :
    w⁻¹.right = w.right⁻¹ := inv_right w

theorem unrestrictedWreathGroup_mul_left (w₁ w₂ : unrestrictedWreathGroup A H X) (x : X) :
    (w₁ * w₂).left x = w₁.left x * w₂.left (w₁.right⁻¹ • x) :=
  TauCeti.PermutationWreathProduct.mul_left w₁ w₂ x

theorem unrestrictedWreathGroup_mul_right (w₁ w₂ : unrestrictedWreathGroup A H X) :
    (w₁ * w₂).right = w₁.right * w₂.right := mul_right w₁ w₂

theorem unrestrictedWreathGroup_inv_left (w : unrestrictedWreathGroup A H X) (x : X) :
    w⁻¹.left x = (w.left (w.right • x))⁻¹ := TauCeti.PermutationWreathProduct.inv_left w x

theorem unrestrictedWreathGroup_inv_right (w : unrestrictedWreathGroup A H X) :
    w⁻¹.right = w.right⁻¹ := inv_right w

/-- Canonical inclusion of the restricted wreath product into the unrestricted wreath product. -/
abbrev restrictedToUnrestrictedHom :
    restrictedWreathGroup A H X →* unrestrictedWreathGroup A H X :=
  toPermutationWreathProduct

theorem restrictedToUnrestrictedHom_left (w : restrictedWreathGroup A H X) :
    (restrictedToUnrestrictedHom w).left = (w.left : X → A) := toPermutationWreathProduct_left w

theorem restrictedToUnrestrictedHom_right (w : restrictedWreathGroup A H X) :
    (restrictedToUnrestrictedHom w).right = w.right := toPermutationWreathProduct_right w

theorem restrictedToUnrestrictedHom_injective : Function.Injective
    (restrictedToUnrestrictedHom : restrictedWreathGroup A H X → unrestrictedWreathGroup A H X) :=
  toPermutationWreathProduct_injective

/-- For finite `X`, the restricted and unrestricted wreath products are canonically
isomorphic. -/
abbrev restrictedEquivUnrestricted [Finite X] :
    restrictedWreathGroup A H X ≃* unrestrictedWreathGroup A H X := equivPermutationWreathProduct

theorem restrictedEquivUnrestricted_left [Finite X] (w : restrictedWreathGroup A H X) :
    (restrictedEquivUnrestricted w).left = (w.left : X → A) :=
  equivPermutationWreathProduct_left w

theorem restrictedEquivUnrestricted_right [Finite X] (w : restrictedWreathGroup A H X) :
    (restrictedEquivUnrestricted w).right = w.right :=
  equivPermutationWreathProduct_right w

@[simp] theorem restrictedEquivUnrestricted_symm_left [Finite X]
    (w : unrestrictedWreathGroup A H X) :
    (((restrictedEquivUnrestricted (A := A) (H := H) (X := X)).symm w).left : X → A) = w.left :=
  (equivPermutationWreathProduct_left _).symm.trans
    (congrArg SemidirectProduct.left (equivPermutationWreathProduct.apply_symm_apply w))

@[simp] theorem restrictedEquivUnrestricted_symm_right [Finite X]
    (w : unrestrictedWreathGroup A H X) :
    ((restrictedEquivUnrestricted (A := A) (H := H) (X := X)).symm w).right = w.right :=
  (equivPermutationWreathProduct_right _).symm.trans
    (congrArg SemidirectProduct.right (equivPermutationWreathProduct.apply_symm_apply w))

theorem restrictedEquivUnrestricted_toMonoidHom [Finite X] :
    (restrictedEquivUnrestricted (A := A) (H := H) (X := X)).toMonoidHom =
      restrictedToUnrestrictedHom :=
  MonoidHom.ext fun w ↦ SemidirectProduct.ext
    ((equivPermutationWreathProduct_left w).trans (toPermutationWreathProduct_left w).symm)
    ((equivPermutationWreathProduct_right w).trans (toPermutationWreathProduct_right w).symm)

theorem restrictedToUnrestrictedHom_bijective_of_finite [Finite X] : Function.Bijective
    (restrictedToUnrestrictedHom : restrictedWreathGroup A H X →
      unrestrictedWreathGroup A H X) := by
  rw [← restrictedEquivUnrestricted_toMonoidHom (A := A) (H := H) (X := X)]
  exact (restrictedEquivUnrestricted (A := A) (H := H) (X := X)).bijective

/-- Over infinite `X` with nontrivial `A`, `restrictedToUnrestrictedHom` is not surjective. -/
theorem not_surjective_restrictedToUnrestrictedHom [Nontrivial A] [Infinite X] :
    ¬ Function.Surjective
      (restrictedToUnrestrictedHom : restrictedWreathGroup A H X → unrestrictedWreathGroup A H X) :=
  fun hsurj ↦ by
    obtain ⟨a, ha⟩ := exists_ne (1 : A)
    obtain ⟨w, hw⟩ := hsurj (inl (fun _ ↦ a))
    have hleft : (w.left : X → A) = fun _ ↦ a := by
      simpa [restrictedToUnrestrictedHom_left] using congrArg SemidirectProduct.left hw
    exact Set.infinite_univ ((show Function.mulSupport (w.left : X → A) = Set.univ by
      ext x; simp [hleft, ha]) ▸ w.left.mulSupport_finite)
end WreathAPI
/-! ### 2. Kaloujnine–Krasner Universal Embedding and Iterated Sylow `p`-Subgroups -/
section KaloujnineKrasnerAndSylow
open GroupTheory.InverseWreathCohom
/-- **Kaloujnine–Krasner Universal Extension Embedding Theorem**. -/
theorem kaloujnineKrasner_universalExtension_embedding {N : Type u} {G : Type v} {Q : Type w}
    [Group N] [Group G] [Group Q] (S : GroupExtension N G Q) :
    ∃ φ : G →* unrestrictedWreathGroup N Q Q, Function.Injective φ ∧
      SemidirectProduct.rightHom.comp φ = S.rightHom ∧ ∀ n : N, (φ (S.inl n)).right = 1 :=
  kaloujnineKrasner_extension_embedding S

/-- Normal-subgroup form of the Kaloujnine–Krasner embedding theorem. -/
theorem kaloujnineKrasner_normalSubgroup_embedding {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] :
    ∃ φ : G →* unrestrictedWreathGroup N (G ⧸ N) (G ⧸ N), Function.Injective φ ∧
      SemidirectProduct.rightHom.comp φ = QuotientGroup.mk' N ∧ ∀ n : N, (φ n).right = 1 :=
  ⟨kaloujnineKrasnerSubgroup N, kaloujnineKrasnerSubgroup_injective N,
    rightHom_comp_kaloujnineKrasnerSubgroup N, fun n ↦
    (DFunLike.congr_fun (rightHom_comp_kaloujnineKrasnerSubgroup N) (n : G)).trans
      ((QuotientGroup.eq_one_iff (n : G)).mpr n.2)⟩

/-- Regular-wreath-product form of the Kaloujnine–Krasner embedding theorem. -/
theorem kaloujnineKrasner_regularWreath_embedding {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] :
    ∃ φ : G →* (N ≀ᵣ (G ⧸ N)), Function.Injective φ ∧
      RegularWreathProduct.rightHom.comp φ = QuotientGroup.mk' N ∧ ∀ n : N, (φ n).right = 1 := by
  obtain ⟨φ, hinj, hcomp, hker⟩ := kaloujnineKrasner_normalSubgroup_embedding N
  let e := regularWreathProdMulEquiv N (G ⧸ N)
  exact ⟨e.toMonoidHom.comp φ, e.injective.comp hinj,
    MonoidHom.ext fun g ↦ (regularWreathProdMulEquiv_right _).trans (DFunLike.congr_fun hcomp g),
    fun n ↦ (regularWreathProdMulEquiv_right _).trans (hker n)⟩

/-- **Sharpness of unrestricted wreath products in Kaloujnine–Krasner**: for nontrivial `N` and
infinite `Q`, `kaloujnineKrasnerSubgroup K` on `N × Q` (`K = ker(snd)`) does not factor through
`restrictedToUnrestrictedHom`. -/
theorem not_factor_kaloujnineKrasnerSubgroup_restricted {N : Type u} {Q : Type v}
    [Group N] [Group Q] [Nontrivial N] [Infinite Q] :
    let K : Subgroup (N × Q) := (MonoidHom.snd N Q).ker
    ¬ ∃ ψ : N × Q →* restrictedWreathGroup K ((N × Q) ⧸ K) ((N × Q) ⧸ K),
        restrictedToUnrestrictedHom.comp ψ = kaloujnineKrasnerSubgroup K := by
  intro K ⟨ψ, hψ⟩
  have _ : Infinite ((N × Q) ⧸ K) := (Equiv.infinite_iff (QuotientGroup.quotientKerEquivOfSurjective
    (MonoidHom.snd N Q) fun q ↦ ⟨(1, q), rfl⟩).toEquiv).mpr ‹Infinite Q›
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦ kaloujnineKrasnerSubgroup_injective K <|
    ((DFunLike.congr_fun hψ x).symm.trans (congrArg restrictedToUnrestrictedHom hxy)).trans
      (DFunLike.congr_fun hψ y)
  have hψ_right : ∀ x : N × Q, (ψ x).right = QuotientGroup.mk' K x := fun x ↦ by
    simpa [restrictedToUnrestrictedHom_right] using
      (congrArg SemidirectProduct.right (DFunLike.congr_fun hψ x)).trans
        (DFunLike.congr_fun (rightHom_comp_kaloujnineKrasnerSubgroup K) x)
  obtain ⟨n, hn⟩ := exists_ne (1 : N); let e : N × Q := (n, 1)
  have hwr : (ψ e).right = 1 := (hψ_right e).trans ((QuotientGroup.eq_one_iff e).mpr rfl)
  have hwl_ne : (ψ e).left ≠ 1 := fun h1 ↦ hn (congrArg Prod.fst
    (hψ_inj (show ψ e = ψ 1 by rw [map_one]; exact SemidirectProduct.ext h1 hwr)))
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : (N × Q) ⧸ K, ((ψ e).left : ((N × Q) ⧸ K) → K) q₀ ≠ 1 := by
    by_contra hall; push Not at hall; exact hwl_ne (RestrictedBase.ext hall)
  have hsupp_univ : Function.mulSupport ((ψ e).left : ((N × Q) ⧸ K) → K) = Set.univ := by
    ext q; simp only [Function.mem_mulSupport, Set.mem_univ, iff_true]
    obtain ⟨q₁, hq₁⟩ := QuotientGroup.mk'_surjective K (q * q₀⁻¹); let g : N × Q := (1, q₁.2)
    have hgr : (ψ g).right = q * q₀⁻¹ := by
      rw [hψ_right, ← hq₁]; change (g : (N × Q) ⧸ K) = (q₁ : (N × Q) ⧸ K)
      rw [QuotientGroup.eq]; change (g⁻¹ * q₁).2 = 1; simp [g]
    have hcomm : ψ g * ψ e * (ψ g)⁻¹ = ψ e := by
      rw [← map_mul, ← map_inv, ← map_mul]; congr 1; ext <;> simp [g, e]
    have hconj := congrFun (congrArg (fun w : restrictedWreathGroup K ((N × Q) ⧸ K) ((N × Q) ⧸ K) ↦
      (w.left : ((N × Q) ⧸ K) → K)) hcomm) q
    rw [restrictedWreathGroup_mul_left_apply, restrictedWreathGroup_mul_left_apply,
      restrictedWreathGroup_inv_left_apply, restrictedWreathGroup_mul_right, hwr, mul_one, hgr,
      show (q * q₀⁻¹)⁻¹ • q = q₀ by simp [smul_eq_mul, mul_assoc],
      show (q * q₀⁻¹) • q₀ = q by simp [smul_eq_mul, mul_assoc]] at hconj
    intro hq1; rw [hq1] at hconj; apply hq₀
    simpa [mul_assoc] using (congrArg (fun x : K ↦ (((ψ g).left : ((N × Q) ⧸ K) → K) q)⁻¹ * x *
      ((ψ g).left : ((N × Q) ⧸ K) → K) q) hconj)
  exact Set.infinite_univ (hsupp_univ ▸ (ψ e).left.mulSupport_finite)

private def iteratedCpWreathEquivIteratedCyclic (p : ℕ) [Fact p.Prime] :
    (k : ℕ) → IteratedCpWreath p k ≃* PaperLib.PermutationWreathProduct.iteratedCyclicWreath p k
  | 0 => MulEquiv.refl PUnit
  | k + 1 =>
    let _ := (iteratedCpWreathAux p k).2
    let _ := (PaperLib.PermutationWreathProduct.iteratedCyclicWreathGroupAux p k).2
    let e := iteratedCpWreathEquivIteratedCyclic p k
    { toFun := fun w ↦ ⟨fun x ↦ e (w.left x), w.right⟩
      invFun := fun w ↦ ⟨fun x ↦ e.symm (w.left x), w.right⟩
      left_inv := fun _ ↦ SemidirectProduct.ext (funext fun _ ↦ e.symm_apply_apply _) rfl
      right_inv := fun _ ↦ SemidirectProduct.ext (funext fun _ ↦ e.apply_symm_apply _) rfl
      map_mul' := fun w₁ w₂ ↦ SemidirectProduct.ext
        (funext fun x ↦ map_mul e (w₁.left x) (w₂.left (w₁.right⁻¹ • x))) rfl }

private theorem nilpotencyClass_congr {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : Group.nilpotencyClass G₁ = Group.nilpotencyClass G₂ := by
  by_cases h₁ : Group.IsNilpotent G₁
  · have _ := Group.nilpotent_of_mulEquiv e
    exact le_antisymm (Group.nilpotencyClass_le_of_surjective e.symm.toMonoidHom e.symm.surjective)
      (Group.nilpotencyClass_le_of_surjective e.toMonoidHom e.surjective)
  · have h₂ : ¬ Group.IsNilpotent G₂ := fun _ ↦ h₁ (Group.nilpotent_of_mulEquiv e.symm)
    rw [Group.nilpotencyClass_of_not_nilpotent h₁, Group.nilpotencyClass_of_not_nilpotent h₂]

theorem sylow_perm_pow_nonempty_mulEquiv_iteratedCpWreath (p : ℕ) [Fact p.Prime] (k : ℕ)
    (P : Sylow p (Equiv.Perm (Fin (p ^ k)))) : Nonempty (P ≃* IteratedCpWreath p k) :=
  ⟨(Sylow.equiv P (iteratedCpWreathSylow p k)).trans (iteratedCpWreathMulEquivSylow p k).symm⟩

theorem iteratedCpWreath_card_eq (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Nat.card (IteratedCpWreath p k) = p ^ (∑ i ∈ Finset.range k, p ^ i) := iteratedCpWreath_card p k

theorem sylow_perm_pow_card_eq (p : ℕ) [Fact p.Prime] (k : ℕ)
    (P : Sylow p (Equiv.Perm (Fin (p ^ k)))) : Nat.card P = p ^ (∑ i ∈ Finset.range k, p ^ i) :=
  let ⟨e⟩ := sylow_perm_pow_nonempty_mulEquiv_iteratedCpWreath p k P
  (Nat.card_congr e.toEquiv).trans (iteratedCpWreath_card_eq p k)

theorem iteratedCpWreath_isNilpotent (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Group.IsNilpotent (IteratedCpWreath p k) :=
  Group.nilpotent_of_mulEquiv (iteratedCpWreathEquivIteratedCyclic p k).symm

theorem iteratedCpWreath_nilpotencyClass (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    Group.nilpotencyClass (IteratedCpWreath p k) = p ^ (k - 1) :=
  (nilpotencyClass_congr (iteratedCpWreathEquivIteratedCyclic p k)).trans
    (PaperLib.PermutationWreathProduct.nilpotencyClass_iteratedCyclicWreath hk)

theorem sylow_perm_pow_nilpotencyClass (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (P : Sylow p (Equiv.Perm (Fin (p ^ k)))) : Group.nilpotencyClass P = p ^ (k - 1) :=
  PaperLib.PermutationWreathProduct.nilpotencyClass_sylow_perm_pow hk (Nat.card_fin (p ^ k)) P
end KaloujnineKrasnerAndSylow
/-! ### 3. Exact Derived Length of Restricted and Unrestricted Wreath Products -/
section DerivedLength
open scoped commutatorElement
private lemma derivedSeries_unrestrictedWreath_eq_bot {A : Type u} {H : Type v} {X : Type w}
    [Group A] [Group H] [MulAction H X] {dA dH : ℕ}
    (hA : Subgroup.derivedSeries A dA = ⊥) (hH : Subgroup.derivedSeries H dH = ⊥) :
    Subgroup.derivedSeries (unrestrictedWreathGroup A H X) (dH + dA) = ⊥ := by
  let W := unrestrictedWreathGroup A H X
  let K : Subgroup W := (SemidirectProduct.rightHom : W →* H).ker
  have hK : Subgroup.derivedSeries W dH ≤ K := fun w hw ↦ by
    have hm := Subgroup.map_derivedSeries_le_derivedSeries
      (SemidirectProduct.rightHom : W →* H) dH ⟨w, hw, rfl⟩
    rwa [hH, Subgroup.mem_bot] at hm
  let inlW : (X → A) →* W := SemidirectProduct.inl
  let eK : (X → A) ≃* K :=
    { toFun := fun f ↦ ⟨inlW f, rfl⟩
      invFun := fun w ↦ w.1.left, left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ Subtype.ext (SemidirectProduct.ext rfl w.2.symm)
      map_mul' := fun f g ↦ Subtype.ext (map_mul inlW f g) }
  have hpi : Subgroup.derivedSeries (X → A) dA = ⊥ := eq_bot_iff.mpr fun f hf ↦
    Subgroup.mem_bot.mpr <| funext fun x ↦ Subgroup.mem_bot.mp (hA ▸
      Subgroup.map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom (fun _ : X ↦ A) x) dA
        ⟨f, hf, rfl⟩)
  have hKdA : Subgroup.derivedSeries K dA = ⊥ := by
    have hm := Subgroup.map_derivedSeries_eq (f := eK.toMonoidHom) eK.surjective dA
    rw [hpi, Subgroup.map_bot] at hm; exact hm.symm
  have hle : ∀ k, Subgroup.derivedSeries W (dH + k) ≤ (Subgroup.derivedSeries K k).map K.subtype :=
    fun k ↦ by
      induction k with
      | zero => rw [Nat.add_zero, Subgroup.derivedSeries_zero]; exact fun w hw ↦ ⟨⟨w, hK hw⟩,
        trivial, rfl⟩
      | succ k ih =>
        rw [← Nat.add_assoc, Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ,
          Subgroup.map_commutator]; exact Subgroup.commutator_mono ih ih
  exact le_antisymm ((hle dA).trans (by rw [hKdA, Subgroup.map_bot])) bot_le

private lemma derivedSeries_eq_bot_of_injective {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    {f : G₁ →* G₂} (hf : Function.Injective f) {n : ℕ} (h₂ : Subgroup.derivedSeries G₂ n = ⊥) :
    Subgroup.derivedSeries G₁ n = ⊥ := eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr <|
  hf (by rw [map_one]; exact Subgroup.mem_bot.mp (h₂ ▸
    Subgroup.map_derivedSeries_le_derivedSeries f n ⟨x, hx, rfl⟩))

theorem unrestrictedWreathGroup_isSolvable {A : Type u} {H : Type v} {X : Type w}
    [Group A] [Group H] [MulAction H X] [Group.IsSolvable A] [Group.IsSolvable H] :
    Group.IsSolvable (unrestrictedWreathGroup A H X) :=
  let ⟨dA, hdA⟩ := Group.IsSolvable.solvable (G := A)
  let ⟨dH, hdH⟩ := Group.IsSolvable.solvable (G := H)
  ⟨⟨dH + dA, derivedSeries_unrestrictedWreath_eq_bot hdA hdH⟩⟩

theorem unrestrictedWreathGroup_derivedLength_le {A : Type u} {H : Type v} {X : Type w}
    [Group A] [Group H] [MulAction H X] [Group.IsSolvable A] [Group.IsSolvable H] :
    Group.derivedLength (unrestrictedWreathGroup A H X) ≤
      Group.derivedLength A + Group.derivedLength H := by
  have _ : Group.IsSolvable (unrestrictedWreathGroup A H X) := unrestrictedWreathGroup_isSolvable
  rw [Group.derivedLength_le_iff, Nat.add_comm]
  exact derivedSeries_unrestrictedWreath_eq_bot Group.derivedSeries_derivedLength_eq_bot
    Group.derivedSeries_derivedLength_eq_bot

theorem restrictedWreathGroup_isSolvable {A : Type u} {H : Type v} {X : Type w}
    [Group A] [Group H] [MulAction H X] [Group.IsSolvable A] [Group.IsSolvable H] :
    Group.IsSolvable (restrictedWreathGroup A H X) :=
  let _ : Group.IsSolvable (unrestrictedWreathGroup A H X) := unrestrictedWreathGroup_isSolvable
  let ⟨n, hn⟩ := Group.IsSolvable.solvable (G := unrestrictedWreathGroup A H X)
  ⟨⟨n, derivedSeries_eq_bot_of_injective restrictedToUnrestrictedHom_injective hn⟩⟩

theorem restrictedWreathGroup_derivedLength_le {A : Type u} {H : Type v} {X : Type w}
    [Group A] [Group H] [MulAction H X] [Group.IsSolvable A] [Group.IsSolvable H] :
    Group.derivedLength (restrictedWreathGroup A H X) ≤
      Group.derivedLength A + Group.derivedLength H := by
  have _ : Group.IsSolvable (restrictedWreathGroup A H X) := restrictedWreathGroup_isSolvable
  have _ : Group.IsSolvable (unrestrictedWreathGroup A H X) := unrestrictedWreathGroup_isSolvable
  exact Group.derivedLength_le_iff.mpr (derivedSeries_eq_bot_of_injective
    restrictedToUnrestrictedHom_injective
    (Group.derivedLength_le_iff.mp unrestrictedWreathGroup_derivedLength_le))

/-- **Exact Derived Length of Standard Restricted Wreath Products**. -/
theorem standardRestrictedWreathGroup_derivedLength_add_one {A : Type u} {H : Type v}
    [Group A] [Group H] [Group.IsSolvable A] [IsMulCommutative H] [Nontrivial H] :
    Group.derivedLength (standardRestrictedWreathGroup A H) = Group.derivedLength A + 1 := by
  let W := standardRestrictedWreathGroup A H
  have _ : Group.IsSolvable W := restrictedWreathGroup_isSolvable
  have hHlen := Group.derivedLength_eq_one_iff.mpr ⟨‹Nontrivial H›, ‹IsMulCommutative H›⟩
  have hle : Group.derivedLength W ≤ Group.derivedLength A + 1 := by
    simpa [hHlen] using restrictedWreathGroup_derivedLength_le (A := A) (H := H) (X := H)
  have hd1_ker : Subgroup.derivedSeries W 1 ≤ (SemidirectProduct.rightHom : W →* H).ker := by
    rw [Subgroup.derivedSeries_one]; change ⁅(⊤ : Subgroup W), ⊤⁆ ≤ _; rw [Subgroup.commutator_le]
    intro x _ y _; change (x * y * x⁻¹ * y⁻¹).right = 1
    rw [restrictedWreathGroup_mul_right, restrictedWreathGroup_mul_right,
      restrictedWreathGroup_mul_right, restrictedWreathGroup_inv_right,
      restrictedWreathGroup_inv_right, IsMulCommutative.is_comm.comm x.right y.right]; group
  obtain ⟨h₀, hh₀⟩ := exists_ne (1 : H)
  let evalOne : Subgroup.derivedSeries W 1 →* A :=
    { toFun := fun w ↦ (w.1.left : H → A) 1, map_one' := rfl, map_mul' := fun u v ↦ by
        have hu : u.1.right = 1 := hd1_ker u.2
        change ((u.1 * v.1).left : H → A) 1 = (u.1.left : H → A) 1 * (v.1.left : H → A) 1
        rw [restrictedWreathGroup_mul_left_apply, hu, inv_one, one_smul] }
  have heval_surj : Function.Surjective evalOne := fun a ↦ by
    let s : W := RestrictedWreathProduct.single (1 : H) a; let r : W := SemidirectProduct.inr h₀
    refine ⟨⟨⁅s, r⁆, Subgroup.derivedSeries_one W ▸ Subgroup.commutator_mem_commutator
      (Subgroup.mem_top _) (Subgroup.mem_top _)⟩, ?_⟩
    have hc_eq : (⁅s, r⁆ : W) = s * RestrictedWreathProduct.single h₀ a⁻¹ := by
      change s * r * s⁻¹ * r⁻¹ = _
      rw [show s * r * s⁻¹ * r⁻¹ = s * (r * s⁻¹ * r⁻¹) by group,
        show s⁻¹ = RestrictedWreathProduct.single (1 : H) a⁻¹ from (map_inv _ a).symm,
        RestrictedWreathProduct.inr_conj_single]; simp [smul_eq_mul]
    change ((⁅s, r⁆ : W).left : H → A) 1 = a
    rw [hc_eq, restrictedWreathGroup_mul_left_apply,
      show s.right = 1 from RestrictedWreathProduct.right_single _ _, inv_one, one_smul,
      show s.left = RestrictedBase.single 1 a from RestrictedWreathProduct.left_single _ _,
      RestrictedWreathProduct.left_single, RestrictedBase.single_apply_self,
      RestrictedBase.single_apply_of_ne hh₀.symm, mul_one]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (fun h0 ↦
    not_subsingleton W (Group.derivedLength_eq_zero_iff.mp h0))
  have hW_bot : Subgroup.derivedSeries W (1 + k) = ⊥ := by
    rw [Nat.add_comm, ← Nat.succ_eq_add_one, ← hk]; exact Group.derivedSeries_derivedLength_eq_bot
  have hD1_le : ∀ m, (Subgroup.derivedSeries (Subgroup.derivedSeries W 1) m).map
      (Subgroup.derivedSeries W 1).subtype ≤ Subgroup.derivedSeries W (1 + m) := fun m ↦ by
    induction m with
    | zero => intro _ ⟨x, _, hx⟩; rw [← hx]; exact x.2
    | succ m ih =>
      rw [← Nat.add_assoc, Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ,
        Subgroup.map_commutator]; exact Subgroup.commutator_mono ih ih
  have hD1_bot : Subgroup.derivedSeries (Subgroup.derivedSeries W 1) k = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr <|
      Subtype.ext (Subgroup.mem_bot.mp (hW_bot ▸ hD1_le k ⟨x, hx, rfl⟩))
  have hA_le_k : Group.derivedLength A ≤ k := Group.derivedLength_le_iff.mpr (by
    rw [← Subgroup.map_derivedSeries_eq heval_surj k, hD1_bot, Subgroup.map_bot])
  change Group.derivedLength W = Group.derivedLength A + 1; omega

/-- **Exact Derived Length of Unrestricted Standard Wreath Products**. -/
theorem unrestrictedWreathGroup_derivedLength_add_one {A : Type u} {H : Type v}
    [Group A] [Group H] [Group.IsSolvable A] [IsMulCommutative H] [Nontrivial H] :
    Group.derivedLength (unrestrictedWreathGroup A H H) = Group.derivedLength A + 1 := by
  have _ : Group.IsSolvable (unrestrictedWreathGroup A H H) := unrestrictedWreathGroup_isSolvable
  have _ : Group.IsSolvable (standardRestrictedWreathGroup A H) := restrictedWreathGroup_isSolvable
  have hle : Group.derivedLength (unrestrictedWreathGroup A H H) ≤ Group.derivedLength A + 1 :=
    by simpa [Group.derivedLength_eq_one_iff.mpr ⟨‹Nontrivial H›, ‹IsMulCommutative H›⟩] using
      unrestrictedWreathGroup_derivedLength_le (A := A) (H := H) (X := H)
  have hge : Group.derivedLength (standardRestrictedWreathGroup A H) ≤
      Group.derivedLength (unrestrictedWreathGroup A H H) := Group.derivedLength_le_iff.mpr
    (derivedSeries_eq_bot_of_injective restrictedToUnrestrictedHom_injective
      Group.derivedSeries_derivedLength_eq_bot)
  rw [standardRestrictedWreathGroup_derivedLength_add_one] at hge; omega
end DerivedLength
/-! ### 4. Baumslag's (1959) Nilpotency Criterion for Standard Wreath Products -/
section BaumslagCriterion
open scoped commutatorElement
/-- For nontrivial `A` and infinite `H`, `center (standardRestrictedWreathGroup A H) = ⊥`. -/
theorem center_standardRestrictedWreathGroup_eq_bot_of_infinite {A : Type u} {H : Type v}
    [Group A] [Group H] [Nontrivial A] [Infinite H] :
    Subgroup.center (standardRestrictedWreathGroup A H) = ⊥ := eq_bot_iff.mpr fun z hz ↦ by
  have hcomm := Subgroup.mem_center_iff.mp hz; obtain ⟨a, ha⟩ := exists_ne (1 : A)
  have hzr : z.right = 1 := by
    have hc : z * RestrictedWreathProduct.single (Γ := H) (1 : H) a * z⁻¹ =
        RestrictedWreathProduct.single (Γ := H) (1 : H) a := by
      rw [← hcomm (RestrictedWreathProduct.single (1 : H) a), mul_assoc, mul_inv_cancel, mul_one]
    rw [RestrictedWreathProduct.conj_single, smul_eq_mul, mul_one] at hc
    have hconj_ne : (z.left : H → A) z.right * a * ((z.left : H → A) z.right)⁻¹ ≠ 1 := fun h1 ↦
      ha (by simpa [mul_assoc] using
        congrArg (fun x ↦ ((z.left : H → A) z.right)⁻¹ * x * (z.left : H → A) z.right) h1)
    have hsupp := congrArg (fun w : standardRestrictedWreathGroup A H ↦ w.left.support) hc
    simp only [RestrictedWreathProduct.left_single, RestrictedBase.support_single_of_ne hconj_ne,
      RestrictedBase.support_single_of_ne ha] at hsupp
    exact Finset.singleton_injective hsupp
  have hzl : z.left = 1 := by
    have hz_inl : z = SemidirectProduct.inl z.left := SemidirectProduct.ext rfl (by simp [hzr])
    have hconst : ∀ h : H, (z.left : H → A) h = (z.left : H → A) 1 := fun h ↦ by
      have hc : SemidirectProduct.inr h * z * (SemidirectProduct.inr h)⁻¹ = z := by
        rw [hcomm (SemidirectProduct.inr h), mul_assoc, mul_inv_cancel, mul_one]
      rw [hz_inl, RestrictedWreathProduct.inr_conj_inl] at hc
      simpa using (congrFun (congrArg (fun w : standardRestrictedWreathGroup A H ↦
        (w.left : H → A)) hc) h).symm
    have h1 : (z.left : H → A) 1 = 1 := by
      by_contra hne; exact Set.infinite_univ ((show Function.mulSupport (z.left : H → A) = Set.univ
        by ext h; simp [hconst h, hne]) ▸ z.left.mulSupport_finite)
    exact RestrictedBase.ext fun h ↦ (hconst h).trans h1
  exact Subgroup.mem_bot.mpr (SemidirectProduct.ext hzl hzr)

private def zmodDiff {q : ℕ} (f : ZMod q → ℤ) : ZMod q → ℤ := fun i ↦ f i - f (i - 1)

private def zmodSum {q : ℕ} [NeZero q] (f : ZMod q → ℤ) : ℤ := ∑ i : ZMod q, f i

private def zmodPreimage {q : ℕ} [NeZero q] (f : ZMod q → ℤ) : ZMod q → ℤ :=
  fun i ↦ ∑ j : ZMod q, (j.val : ℤ) * f (i + 1 + j)

private lemma zmodDiff_iterate_preimage {q : ℕ} [NeZero q] (n : ℕ) (f : ZMod q → ℤ)
    (hf : zmodSum f = 0) : zmodDiff^[n] (zmodPreimage^[n] f) = fun i ↦ ((q ^ n : ℕ) : ℤ) * f i := by
  have hsmul : ∀ (k : ℕ) (m : ℤ) (g : ZMod q → ℤ),
      zmodDiff^[k] (fun i ↦ m * g i) = fun i ↦ m * (zmodDiff^[k] g i) := fun k m g ↦ by
    induction k generalizing g with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, show zmodDiff (fun i ↦ m * g i) = fun i ↦ m * zmodDiff g i
        from funext fun i ↦ by simp only [zmodDiff]; ring, ih, Function.iterate_succ_apply]
  have hsum_step : ∀ g : ZMod q → ℤ, zmodSum g = 0 → zmodSum (zmodPreimage g) = 0 := fun g hg ↦ by
    unfold zmodSum zmodPreimage; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsh : ∑ i : ZMod q, g (i + 1 + j) = zmodSum g :=
      Fintype.sum_equiv (Equiv.addRight (1 + j)) _ _ (fun i ↦ by dsimp; ring_nf)
    rw [← Finset.mul_sum, hsh, hg, mul_zero]
  have hdiff_pre : ∀ g : ZMod q → ℤ, zmodSum g = 0 →
      zmodDiff (zmodPreimage g) = fun i ↦ (q : ℤ) * g i := fun g hg ↦ by
    ext i; simp only [zmodDiff, zmodPreimage]
    have hsh2 : ∑ j : ZMod q, (j.val : ℤ) * g (i - 1 + 1 + j) =
        ∑ j : ZMod q, ((j + 1).val : ℤ) * g (i + 1 + j) :=
      (Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ _ fun j ↦ by
        dsimp; congr 2; ring).symm
    rw [hsh2, ← Finset.sum_sub_distrib]
    have hcoeff : ∀ j : ZMod q, ((j.val : ℤ) * g (i + 1 + j) - ((j + 1).val : ℤ) * g (i + 1 + j)) =
        (if j = -1 then (q : ℤ) * g (i + 1 + j) else 0) - g (i + 1 + j) := fun j ↦ by
      have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
      by_cases hj : j = -1
      · subst hj
        have hneg1 : (-1 : ZMod q).val = q - 1 := by
          rw [show (-1 : ZMod q) = ((q - 1 : ℕ) : ZMod q) by
            rw [Nat.cast_sub hq, ZMod.natCast_self, zero_sub, Nat.cast_one]]
          exact ZMod.val_natCast_of_lt (by omega)
        simp only [neg_add_cancel, ZMod.val_zero, Nat.cast_zero, zero_mul, sub_zero, ↓reduceIte,
          hneg1, Nat.cast_sub hq]; push_cast; ring
      · have hlt : j.val + 1 < q := by
          have hle := ZMod.val_lt j; by_contra hge
          apply hj; rw [← add_eq_zero_iff_eq_neg, ← ZMod.natCast_zmod_val j, ← Nat.cast_one,
            ← Nat.cast_add, show j.val + 1 = q by omega, ZMod.natCast_self]
        have hv : (j + 1).val = j.val + 1 := by
          rw [ZMod.val_add, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt hlt]
        simp only [hj, ↓reduceIte, hv]; push_cast; ring
    simp_rw [hcoeff]; rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    have htot : ∑ j : ZMod q, g (i + 1 + j) = 0 :=
      (Fintype.sum_equiv (Equiv.addLeft (i + 1)) _ _ (fun _ ↦ rfl)).trans hg
    simp [htot]
  induction n with
  | zero => simp
  | succ n ih =>
    have hsum : ∀ k, zmodSum (zmodPreimage^[k] f) = 0 := fun k ↦ by
      induction k with
      | zero => exact hf
      | succ k ihk => rw [Function.iterate_succ_apply']; exact hsum_step _ ihk
    rw [Function.iterate_succ_apply (f := zmodDiff),
      Function.iterate_succ_apply' (f := zmodPreimage), hdiff_pre _ (hsum n), hsmul, ih]
    ext i; push_cast [pow_succ]; ring

private lemma pow_prime_pow_eq_one_of_nilpotent_wreath {A : Type u} {H : Type v}
    [Group A] [Group H] [Finite H] (hNil : Group.IsNilpotent (standardRestrictedWreathGroup A H))
    {q : ℕ} (hq : q.Prime) (hq_dvd : q ∣ Nat.card H) :
    ∀ a : A, a ^ (q ^ Group.nilpotencyClass (standardRestrictedWreathGroup A H)) = 1 := by
  classical
  have _ : Fact q.Prime := ⟨hq⟩; have _ : NeZero q := ⟨hq.ne_zero⟩
  let W := standardRestrictedWreathGroup A H; let c := Group.nilpotencyClass W
  obtain ⟨h, hord⟩ := exists_prime_orderOf_dvd_card' q hq_dvd
  have hinj_pow : Function.Injective (fun i : ZMod q ↦ h ^ i.val) := fun i j hij ↦ by
    have hmod : i.val % orderOf h = j.val % orderOf h := pow_eq_pow_iff_modEq.mp hij
    rw [hord, Nat.mod_eq_of_lt (ZMod.val_lt i), Nat.mod_eq_of_lt (ZMod.val_lt j)] at hmod
    exact ZMod.val_injective q hmod
  have hmul_pow : ∀ i : ZMod q, h * h ^ i.val = h ^ (i + 1).val := fun i ↦ by
    rw [← pow_succ', ← pow_mod_orderOf, hord, ← ZMod.val_natCast]; simp
  have hinv_mul_pow : ∀ i : ZMod q, h⁻¹ * h ^ i.val = h ^ (i - 1).val := fun i ↦ by
    have h1 := hmul_pow (i - 1); rw [sub_add_cancel] at h1; rw [← h1, inv_mul_cancel_left]
  intro a
  let baseMap : (ZMod q → ℤ) → RestrictedBase A H := fun f ↦
    ⟨fun x ↦ if hx : ∃ i : ZMod q, h ^ i.val = x then a ^ f hx.choose else 1,
      Subgroup.mem_restrictedPi.mpr (Set.toFinite _)⟩
  have hbm_pow : ∀ (f : ZMod q → ℤ) (i : ZMod q), (baseMap f : H → A) (h ^ i.val) = a ^ f i := by
    intro f i; have hex : ∃ j : ZMod q, h ^ j.val = h ^ i.val := ⟨i, rfl⟩
    simp only [baseMap, hex, ↓reduceDIte]; rw [hinj_pow hex.choose_spec]
  have hbm_other : ∀ (f : ZMod q → ℤ) (x : H), (¬ ∃ i : ZMod q, h ^ i.val = x) →
      (baseMap f : H → A) x = 1 := fun _ _ hx ↦ by simp only [baseMap, hx, ↓reduceDIte]
  have hbm_neg : ∀ f : ZMod q → ℤ, baseMap (-f) = (baseMap f)⁻¹ := fun f ↦
    RestrictedBase.ext fun x ↦ by
      by_cases hx : ∃ i : ZMod q, h ^ i.val = x
      · obtain ⟨i, rfl⟩ := hx; change (baseMap (-f) : H → A) _ = ((baseMap f : H → A) _)⁻¹
        rw [hbm_pow, hbm_pow, Pi.neg_apply, zpow_neg]
      · change (baseMap (-f) : H → A) _ = ((baseMap f : H → A) _)⁻¹
        rw [hbm_other _ _ hx, hbm_other _ _ hx, inv_one]
  let ψ : (ZMod q → ℤ) → W := fun f ↦ SemidirectProduct.inl (baseMap f)
  have hψ_comm : ∀ f : ZMod q → ℤ, ⁅ψ f, (SemidirectProduct.inr h : W)⁆ = ψ (zmodDiff f) := by
    intro f; rw [commutatorElement_def]
    change SemidirectProduct.inl (baseMap f) * SemidirectProduct.inr h *
        (SemidirectProduct.inl (baseMap f))⁻¹ * (SemidirectProduct.inr h)⁻¹ = _
    rw [← map_inv, ← hbm_neg, show SemidirectProduct.inl (baseMap f) * SemidirectProduct.inr h *
        SemidirectProduct.inl (baseMap (-f)) * (SemidirectProduct.inr h)⁻¹ =
        SemidirectProduct.inl (baseMap f) * (SemidirectProduct.inr h *
          SemidirectProduct.inl (baseMap (-f)) * (SemidirectProduct.inr h)⁻¹) by group,
      RestrictedWreathProduct.inr_conj_inl, ← map_mul]
    congr 1; refine RestrictedBase.ext fun x ↦ ?_
    rw [Subgroup.coe_mul, Pi.mul_apply, RestrictedBase.shiftHom_apply_coe, smul_eq_mul]
    by_cases hx : ∃ i : ZMod q, h ^ i.val = x
    · obtain ⟨i, rfl⟩ := hx
      rw [hinv_mul_pow, hbm_pow, hbm_pow, hbm_pow, Pi.neg_apply, ← zpow_add, zmodDiff,
        ← sub_eq_add_neg]
    · have hx' : ¬ ∃ i : ZMod q, h ^ i.val = h⁻¹ * x :=
        fun ⟨i, hi⟩ ↦ hx ⟨i + 1, by rw [← hmul_pow, hi, mul_inv_cancel_left]⟩
      rw [hbm_other _ _ hx, hbm_other _ _ hx', hbm_other _ _ hx, mul_one]
  have hψ_mem : ∀ (k : ℕ) (f : ZMod q → ℤ),
      ψ (zmodDiff^[k] f) ∈ (⊤ : Subgroup W).lowerCentralSeries k := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ Subgroup.mem_top _
    | succ k ih =>
      intro f; rw [Function.iterate_succ_apply', ← hψ_comm, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator (ih f) (Subgroup.mem_top _)
  let f₀ : ZMod q → ℤ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
  have h01 : (0 : ZMod q) ≠ 1 := by have _ : Fact (1 < q) := ⟨hq.one_lt⟩; exact zero_ne_one
  have hf₀_sum : zmodSum f₀ = 0 := by
    unfold zmodSum
    rw [show (Finset.univ : Finset (ZMod q)) = insert 0 (insert 1 (Finset.univ \ {0, 1})) by
        ext x; simp; tauto, Finset.sum_insert (by simp [h01]), Finset.sum_insert (by simp),
      Finset.sum_eq_zero fun x hx ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hx; simp [f₀, hx.1, hx.2]]
    simp [f₀, h01.symm]
  have hmem := hψ_mem c (zmodPreimage^[c] f₀)
  rw [Subgroup.lowerCentralSeries_nilpotencyClass, Subgroup.mem_bot,
    zmodDiff_iterate_preimage c f₀ hf₀_sum] at hmem
  have hcoord := congrFun (congrArg (fun w : W ↦ (w.left : H → A)) hmem) (h ^ (0 : ZMod q).val)
  change (baseMap (fun i ↦ ((q ^ c : ℕ) : ℤ) * f₀ i) : H → A) (h ^ (0 : ZMod q).val) = 1 at hcoord
  rw [hbm_pow (fun i ↦ ((q ^ c : ℕ) : ℤ) * f₀ i) 0] at hcoord
  simp only [f₀, ↓reduceIte, mul_one, zpow_natCast] at hcoord; exact hcoord

private def HasPCentralFiltration (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ (c : ℕ) (F : ℕ → Subgroup G), 1 ≤ c ∧ F 0 = ⊤ ∧ F c = ⊥ ∧ (∀ r, (F r).Normal) ∧
    (∀ r < c, ⁅F r, ⊤⁆ ≤ F (r + 1)) ∧ (∀ r < c, ∀ g ∈ F r, g ^ p ∈ F (r + 1))

private lemma hasPCentralFiltration_of_injective {p : ℕ} {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [Group G₂] (φ : G₁ →* G₂) (hφ : Function.Injective φ)
    (h₂ : HasPCentralFiltration p G₂) : HasPCentralFiltration p G₁ := by
  obtain ⟨c, F, hc, hF0, hFc, hFnorm, hFcomm, hFpow⟩ := h₂
  refine ⟨c, fun r ↦ (F r).comap φ, hc, by simp [hF0],
    by ext x; simp [hFc, show φ x = 1 ↔ x = 1 from map_eq_one_iff φ hφ],
    fun r ↦ by have _ := hFnorm r; infer_instance, fun r hr ↦ Subgroup.commutator_le.mpr
      fun x hx y _ ↦ ?_,
    fun r hr x hx ↦ by change φ (x ^ p) ∈ F (r + 1); rw [map_pow]; exact hFpow r hr (φ x) hx⟩
  change φ ⁅x, y⁆ ∈ F (r + 1); rw [show φ ⁅x, y⁆ = ⁅φ x, φ y⁆ by simp [commutatorElement_def]]
  exact hFcomm r hr (Subgroup.commutator_mem_commutator (Subgroup.mem_comap.mp hx)
    (Subgroup.mem_top _))

private lemma isNilpotent_of_hasPCentralFiltration {p : ℕ} {G : Type*} [Group G]
    (hF : HasPCentralFiltration p G) : Group.IsNilpotent G := by
  obtain ⟨c, F, _, hF0, hFc, _, hFcomm, _⟩ := hF; rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  have hle : ∀ m ≤ c, (⊤ : Subgroup G).lowerCentralSeries m ≤ F m := fun m ↦ by
    induction m with
    | zero => intro _; rw [Subgroup.lowerCentralSeries_zero, hF0]
    | succ m ih =>
      intro hm; rw [Subgroup.lowerCentralSeries_succ]
      exact (Subgroup.commutator_mono (ih (Nat.le_of_succ_le hm)) le_rfl).trans
        (hFcomm m (Nat.lt_of_succ_le hm))
  exact ⟨c, le_antisymm ((hle c le_rfl).trans hFc.le) bot_le⟩

private lemma hasPCentralFiltration_of_nilpotent_pow {p : ℕ} {A : Type u} [Group A]
    (hNil : Group.IsNilpotent A) {e : ℕ} (he : ∀ a : A, a ^ (p ^ e) = 1) :
    HasPCentralFiltration p A := by
  by_cases hsub : Subsingleton A
  · exact ⟨1, fun r ↦ if r = 0 then ⊤ else ⊥, le_rfl, rfl, rfl,
      fun r ↦ by by_cases hr : r = 0 <;> simp [hr],
      fun r hr x _ ↦ by rw [Nat.lt_one_iff.mp hr]; exact Subsingleton.elim x 1,
      fun r hr a _ ↦ by rw [Nat.lt_one_iff.mp hr]; exact Subsingleton.elim (a ^ p) 1⟩
  · let d := Group.nilpotencyClass A
    have hd_pos : 1 ≤ d := by
      by_contra h0; exact hsub (Group.nilpotencyClass_zero_iff_subsingleton.mp (by omega))
    have he_pos : 1 ≤ e := by
      by_contra h0; exact hsub ⟨fun a b ↦ (by simpa [show e = 0 by omega] using he a : a = 1).trans
        (by simpa [show e = 0 by omega] using he b : b = 1).symm⟩
    let γ : ℕ → Subgroup A := fun r ↦ (⊤ : Subgroup A).lowerCentralSeries r
    have hγ_anti : ∀ r, γ (r + 1) ≤ γ r := fun r ↦ by
      rw [show γ (r + 1) = ⁅γ r, ⊤⁆ from Subgroup.lowerCentralSeries_succ _ r,
        Subgroup.commutator_le]
      intro x hx y _; simpa [commutatorElement_def, mul_assoc] using Subgroup.mul_mem _ hx
        (Subgroup.Normal.conj_mem (H := γ r) x⁻¹ (Subgroup.inv_mem _ hx) y)
    let G : ℕ → ℕ → Subgroup A := fun r j ↦
      Subgroup.closure {x : A | ∃ y ∈ γ r, x = y ^ (p ^ j)} ⊔ γ (r + 1)
    have hG_le : ∀ r j, G r j ≤ γ r := fun r j ↦ sup_le (by
      rw [Subgroup.closure_le]; rintro _ ⟨y, hy, rfl⟩; exact Subgroup.pow_mem _ hy _) (hγ_anti r)
    have hG_zero : ∀ r, G r 0 = γ r := fun r ↦ le_antisymm (hG_le r 0)
      fun x hx ↦ Subgroup.mem_sup_left (Subgroup.subset_closure ⟨x, hx, by simp⟩)
    have hG_e : ∀ r, G r e = γ (r + 1) := fun r ↦ le_antisymm (sup_le (by
      rw [Subgroup.closure_le]; rintro _ ⟨y, _, rfl⟩; rw [he y]; exact Subgroup.one_mem _) le_rfl)
      le_sup_right
    have hG_norm : ∀ r j, (G r j).Normal := fun r j ↦ by
      let S : Set A := {x : A | ∃ y ∈ γ r, x = y ^ (p ^ j)}
      have _ : (Subgroup.closure S).Normal := ⟨fun x hx g ↦ Subgroup.closure_induction (k := S)
          (p := fun z _ ↦ g * z * g⁻¹ ∈ Subgroup.closure S)
          (fun _ ⟨y, hy, h⟩ ↦ h ▸ Subgroup.subset_closure
            ⟨g * y * g⁻¹, Subgroup.Normal.conj_mem (H := γ r) y hy g,
              (conj_pow (a := g) (b := y) (i := p ^ j)).symm⟩)
          (by simp) (fun _ _ _ _ ha hb ↦ by simpa [mul_assoc] using Subgroup.mul_mem _ ha hb)
          (fun _ _ ha ↦ by simpa [mul_assoc] using Subgroup.inv_mem _ ha) hx⟩
      exact Subgroup.sup_normal _ _
    have hG_comm : ∀ r j, ⁅G r j, ⊤⁆ ≤ G r (j + 1) := fun r j ↦
      (Subgroup.commutator_mono (hG_le r j) le_rfl).trans
        (by rw [← Subgroup.lowerCentralSeries_succ]; exact le_sup_right)
    have hG_pow : ∀ r j, ∀ a ∈ G r j, a ^ p ∈ G r (j + 1) := fun r j ↦ by
      let K : Subgroup A := γ (r + 1)
      have hcomm_quot : ∀ x ∈ γ r, ∀ y ∈ γ r,
          Commute (QuotientGroup.mk' K x) (QuotientGroup.mk' K y) := fun x hx y hy ↦ by
        rw [commute_iff_eq, ← mul_inv_eq_one, ← map_mul, ← map_mul, ← map_inv, ← map_mul,
          ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
        simpa [K, γ, commutatorElement_def, mul_assoc, mul_inv_rev] using
          (Subgroup.lowerCentralSeries_succ (⊤ : Subgroup A) r ▸
            Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y) :
              ⁅x, y⁆ ∈ (⊤ : Subgroup A).lowerCentralSeries (r + 1))
      let P : Subgroup A :=
        { carrier := {x ∈ γ r | x ^ p ∈ G r (j + 1)}, one_mem' := ⟨Subgroup.one_mem _, by simp⟩
          mul_mem' := fun {a b} hx hy ↦ ⟨Subgroup.mul_mem _ hx.1 hy.1, by
            have hq : QuotientGroup.mk' K ((a * b) ^ p) = QuotientGroup.mk' K (a ^ p * b ^ p) := by
              rw [map_pow, map_mul, (hcomm_quot a hx.1 b hy.1).mul_pow, ← map_pow, ← map_pow,
                ← map_mul]
            have hdiv : (a ^ p * b ^ p)⁻¹ * (a * b) ^ p ∈ K := by
              rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker, map_mul, map_inv, hq,
                inv_mul_cancel]
            simpa [mul_assoc] using Subgroup.mul_mem _ (Subgroup.mul_mem _ hx.2 hy.2)
              (Subgroup.mem_sup_right hdiv)⟩
          inv_mem' := fun hx ↦ ⟨Subgroup.inv_mem _ hx.1,
            by rw [inv_pow]; exact Subgroup.inv_mem _ hx.2⟩ }
      exact fun a ha ↦ (sup_le (c := P) (by
        rw [Subgroup.closure_le]; rintro _ ⟨y, hy, rfl⟩
        exact ⟨Subgroup.pow_mem _ hy _, Subgroup.mem_sup_left
          (Subgroup.subset_closure ⟨y, hy, by rw [← pow_mul, ← pow_succ]⟩)⟩)
        (fun x hx ↦ ⟨hγ_anti r hx, Subgroup.mem_sup_right (Subgroup.pow_mem _ hx p)⟩) ha).2
    let c := d * e; let F : ℕ → Subgroup A := fun m ↦ if m < c then G (m / e) (m % e) else ⊥
    have hc_pos : 1 ≤ c := Nat.mul_pos hd_pos he_pos
    have hF_succ : ∀ m < c, F (m + 1) = G (m / e) (m % e + 1) := fun m hm ↦ by
      have hdiv_eq := Nat.div_add_mod m e
      have hdiv_lt : m / e < d := Nat.div_lt_of_lt_mul (by simpa [c, mul_comm] using hm)
      have hmod_lt : m % e < e := Nat.mod_lt m he_pos; have hc_eq : c = d * e := rfl
      by_cases hmod : m % e + 1 < e
      · have hm1 : m + 1 < c := by
          have : e * (m / e + 1) ≤ e * d := Nat.mul_le_mul_left e hdiv_lt; nlinarith
        have hm_eq : m + 1 = e * (m / e) + (m % e + 1) := by omega
        simp only [F, hm1, ↓reduceIte, show (m + 1) / e = m / e by
            rw [hm_eq, Nat.mul_add_div he_pos, Nat.div_eq_of_lt hmod, add_zero],
          show (m + 1) % e = m % e + 1 by rw [hm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]]
      · have hmod_eq : m % e + 1 = e := by omega
        have hm1_eq : m + 1 = e * (m / e + 1) := by nlinarith
        by_cases hm1 : m + 1 < c
        · simp only [F, hm1, ↓reduceIte,
            show (m + 1) / e = m / e + 1 by rw [hm1_eq, Nat.mul_div_cancel_left _ he_pos],
            show (m + 1) % e = 0 by rw [hm1_eq, Nat.mul_mod_right], hmod_eq, hG_zero, hG_e]
        · have hdiv_eq' : m / e + 1 = d := by
            have : d ≤ m / e + 1 := Nat.le_of_mul_le_mul_left (by nlinarith) he_pos; omega
          simp only [F, hm1, ↓reduceIte, hmod_eq, hG_e, hdiv_eq', γ, d]
          exact (Subgroup.lowerCentralSeries_nilpotencyClass (G := A)).symm
    exact ⟨c, F, hc_pos, by
        simp only [F, show 0 < c by omega, ↓reduceIte, Nat.zero_div, Nat.zero_mod, hG_zero, γ]
        exact Subgroup.lowerCentralSeries_zero _,
      by simp [F], fun r ↦ by simp only [F]; split_ifs <;> [exact hG_norm _ _; infer_instance],
      fun m hm ↦ by rw [hF_succ m hm]; simp only [F, hm, ↓reduceIte]; exact hG_comm _ _,
      fun m hm a ha ↦ by
        rw [hF_succ m hm]; simp only [F, hm, ↓reduceIte] at ha; exact hG_pow _ _ a ha⟩

private noncomputable def primeOrderMulEquivZMod {Q : Type v} [Group Q] [Finite Q] {p : ℕ}
    [hp : Fact p.Prime] (hcard : Nat.card Q = p) : Q ≃* Multiplicative (ZMod p) := by
  classical
  have _ : NeZero p := ⟨hp.out.ne_zero⟩; have _ : IsCyclic Q := isCyclic_of_prime_card hcard
  let g : Q := (IsCyclic.exists_generator (α := Q)).choose
  have hord : orderOf g = p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (IsCyclic.exists_generator (α := Q)).choose_spec,
      hcard]
  have hmodp : ∀ n : ℕ, g ^ (n % p) = g ^ n := fun n ↦ by rw [← hord, pow_mod_orderOf]
  let φ : Multiplicative (ZMod p) →* Q :=
    { toFun := fun x ↦ g ^ x.toAdd.val, map_one' := by simp
      map_mul' := fun x y ↦ by
        change g ^ (x.toAdd + y.toAdd).val = g ^ x.toAdd.val * g ^ y.toAdd.val
        rw [← pow_add, ZMod.val_add, hmodp] }
  have hinj : Function.Injective φ := fun x y hxy ↦ by
    have hmod : x.toAdd.val % orderOf g = y.toAdd.val % orderOf g := pow_eq_pow_iff_modEq.mp hxy
    rw [hord, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
    exact Multiplicative.toAdd.injective (ZMod.val_injective p hmod)
  have _ : Fintype Q := Fintype.ofFinite Q
  exact (MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hcard]⟩)).symm

private lemma exists_pCentralFiltration_unrestrictedWreath_step {A : Type u} {H : Type v}
    [Group A] [Group H] (N : Subgroup H) [N.Normal] :
    ∃ φ : unrestrictedWreathGroup A H H →*
      unrestrictedWreathGroup (unrestrictedWreathGroup A N N) (H ⧸ N) (H ⧸ N),
      Function.Injective φ := by
  let S : GroupExtension N H (H ⧸ N) :=
    { inl := N.subtype, rightHom := QuotientGroup.mk' N, inl_injective := N.subtype_injective
      range_inl_eq_ker_rightHom := by rw [Subgroup.range_subtype, QuotientGroup.ker_mk']
      rightHom_surjective := QuotientGroup.mk'_surjective N }
  let σ : S.Section := S.surjInvRightHom
  let kk := GroupTheory.InverseWreathCohom.kaloujnineKrasnerOfSection S σ
  let _ := GroupTheory.InverseWreathCohom.imprimitiveMulAction N (H ⧸ N) N (H ⧸ N)
  let _ : MulAction H (N × (H ⧸ N)) := MulAction.compHom (N × (H ⧸ N)) kk
  have hσr : ∀ q : H ⧸ N, QuotientGroup.mk' N (σ q) = q := fun q ↦ σ.rightInverse_rightHom q
  let β : (N × (H ⧸ N)) ≃ H :=
    { toFun := fun p ↦ σ p.2 * (p.1 : H)
      invFun := fun h ↦ (⟨(σ (QuotientGroup.mk' N h))⁻¹ * h, (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' N ((σ (QuotientGroup.mk' N h))⁻¹ * h) = 1
        rw [map_mul, map_inv, hσr, inv_mul_cancel])⟩, QuotientGroup.mk' N h)
      left_inv := fun ⟨n, q⟩ ↦ by
        have hq : QuotientGroup.mk' N (σ q * (n : H)) = q := by
          have hn1 : QuotientGroup.mk' N (n : H) = 1 := (QuotientGroup.eq_one_iff (n : H)).mpr n.2
          rw [map_mul, hσr, hn1, mul_one]
        exact Prod.ext (Subtype.ext (by simp [hq])) hq
      right_inv := fun _ ↦ by simp }
  have hβ_equiv : ∀ (h : H) (p : N × (H ⧸ N)), β (h • p) = h • β p := fun h ⟨n, q⟩ ↦ by
    have hsm : h • (n, q) = ((kk h).left ((kk h).right • q) • n, (kk h).right • q) :=
      GroupTheory.InverseWreathCohom.imprimitiveMulAction_smul N (H ⧸ N) N (H ⧸ N) (kk h) (n, q)
    rw [hsm]
    have hr : (kk h).right = QuotientGroup.mk' N h :=
      GroupTheory.InverseWreathCohom.kaloujnineKrasnerOfSection_right S σ h
    have hl : ((kk h).left (QuotientGroup.mk' N h * q) : H) =
        (σ (QuotientGroup.mk' N h * q))⁻¹ * h * σ q := by
      have h1 := GroupTheory.InverseWreathCohom.inl_kaloujnineKrasnerOfSection_left S σ h
        (QuotientGroup.mk' N h * q)
      change ((kk h).left (QuotientGroup.mk' N h * q) : H) = (σ (QuotientGroup.mk' N h * q))⁻¹ *
        h * σ ((QuotientGroup.mk' N h)⁻¹ * (QuotientGroup.mk' N h * q)) at h1
      simpa [mul_assoc] using h1
    change σ ((kk h).right * q) * (((kk h).left ((kk h).right * q) : H) * (n : H)) =
      h * (σ q * (n : H))
    rw [hr, hl]; group
  let eIdx :=
    (GroupTheory.InverseWreathCohom.wreathProdCongrIndex (H := A) (G := H) β hβ_equiv).symm
  let W2 := unrestrictedWreathGroup A (unrestrictedWreathGroup N (H ⧸ N) (H ⧸ N)) (N × (H ⧸ N))
  let ι : unrestrictedWreathGroup A H (N × (H ⧸ N)) →* W2 :=
    { toFun := fun w ↦ ⟨w.left, kk w.right⟩, map_one' := SemidirectProduct.ext rfl (map_one kk)
      map_mul' := fun w₁ w₂ ↦ SemidirectProduct.ext (funext fun p ↦ by
        change w₁.left p * w₂.left (w₁.right⁻¹ • p) = w₁.left p * w₂.left ((kk w₁.right)⁻¹ • p)
        rw [← map_inv kk]; rfl) (map_mul kk _ _) }
  have hι_inj : Function.Injective ι := fun _ _ hw ↦ SemidirectProduct.ext
    (congrArg (fun w : W2 ↦ w.left) hw)
    (GroupTheory.InverseWreathCohom.kaloujnineKrasnerOfSection_injective S σ
      (congrArg (fun w : W2 ↦ w.right) hw))
  let eAssoc := (GroupTheory.InverseWreathCohom.wreathProdAssoc A N (H ⧸ N) N (H ⧸ N)).symm
  exact ⟨eAssoc.toMonoidHom.comp (ι.comp eIdx.toMonoidHom),
    eAssoc.injective.comp (hι_inj.comp eIdx.injective)⟩

private lemma exists_pCentralFiltration_unrestrictedWreath {p : ℕ} [hp : Fact p.Prime]
    {A : Type u} [Group A] (hFA : HasPCentralFiltration p A) :
    ∀ (k : ℕ) {H : Type v} [Group H] [Finite H],
      Nat.card H = p ^ k → HasPCentralFiltration p (unrestrictedWreathGroup A H H) := fun k ↦ by
  induction k with
  | zero =>
    intro H _ _ hcard
    have hsub : Subsingleton H := by
      by_contra h; rw [not_subsingleton_iff_nontrivial] at h
      have := Finite.one_lt_card (α := H); rw [pow_zero] at hcard; omega
    let e : unrestrictedWreathGroup A H H ≃* A :=
      { toFun := fun w ↦ w.left 1, invFun := fun a ↦ SemidirectProduct.inl (fun _ ↦ a)
        left_inv := fun w ↦ SemidirectProduct.ext
          (funext fun h ↦ by rw [hsub.elim h 1]; rfl) (hsub.elim _ _)
        right_inv := fun _ ↦ rfl
        map_mul' := fun w₁ w₂ ↦ by
          rw [unrestrictedWreathGroup_mul_left, hsub.elim (w₁.right⁻¹ • (1 : H)) 1] }
    exact hasPCentralFiltration_of_injective e.toMonoidHom e.injective hFA
  | succ k ih =>
    intro H _ _ hcard
    have _ : Group.IsNilpotent H := (IsPGroup.of_card hcard).isNilpotent
    obtain ⟨N, hN_idx, hN_norm⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card
      (show p ∣ Nat.card H by rw [hcard]; exact dvd_pow_self p (Nat.succ_ne_zero k))
    have _ : N.Normal := hN_norm
    have hN_card : Nat.card N = p ^ k := Nat.eq_of_mul_eq_mul_right hp.out.pos
      (by have hlag := Subgroup.card_mul_index N; rwa [hN_idx, hcard, pow_succ] at hlag)
    obtain ⟨c₁, F₁, hc₁, hF₁0, hF₁c, hF₁norm, hF₁comm, hF₁pow⟩ := ih hN_card
    obtain ⟨F', hF'0, hF'c, hF'norm, hF'comm, hF'pow⟩ :=
      PaperLib.PermutationWreathProduct.exists_pCentral_filtration_wreath
        (p := p) hc₁ hF₁0 hF₁c hF₁norm hF₁comm hF₁pow
    let D := unrestrictedWreathGroup A N N
    let eQ : (H ⧸ N) ≃* Multiplicative (ZMod p) :=
      primeOrderMulEquivZMod (by rw [← Subgroup.index_eq_card, hN_idx])
    let eQ_idx : (H ⧸ N) ≃ ZMod p := eQ.toEquiv.trans Multiplicative.toAdd
    let eTop : unrestrictedWreathGroup D (H ⧸ N) (H ⧸ N) ≃*
        unrestrictedWreathGroup D (Multiplicative (ZMod p)) (ZMod p) :=
      { toFun := fun w ↦ ⟨fun x ↦ w.left (eQ_idx.symm x), eQ w.right⟩
        invFun := fun w ↦ ⟨fun q ↦ w.left (eQ_idx q), eQ.symm w.right⟩
        left_inv := fun _ ↦ SemidirectProduct.ext (funext fun _ ↦ by simp) (eQ.symm_apply_apply _)
        right_inv := fun _ ↦ SemidirectProduct.ext (funext fun _ ↦ by simp) (eQ.apply_symm_apply _)
        map_mul' := fun w₁ w₂ ↦ SemidirectProduct.ext (funext fun x ↦ by
          change w₁.left _ * w₂.left (w₁.right⁻¹ * eQ_idx.symm x) =
            w₁.left _ * w₂.left (eQ_idx.symm ((eQ w₁.right)⁻¹ • x))
          congr 1; apply congrArg w₂.left; apply eQ_idx.injective
          simp only [Equiv.apply_symm_apply]
          change Multiplicative.toAdd (eQ (w₁.right⁻¹ * eQ_idx.symm x)) = (eQ w₁.right)⁻¹ • x
          rw [map_mul, toAdd_mul, map_inv, toAdd_inv,
            show Multiplicative.toAdd (eQ (eQ_idx.symm x)) = x from eQ_idx.apply_symm_apply x]
          rfl) (map_mul eQ _ _) }
    obtain ⟨φ, hφ⟩ := exists_pCentralFiltration_unrestrictedWreath_step (A := A) N
    exact hasPCentralFiltration_of_injective (eTop.toMonoidHom.comp φ) (eTop.injective.comp hφ)
      ⟨p * c₁, F', Nat.mul_pos hp.out.pos hc₁, hF'0, hF'c, hF'norm, hF'comm, hF'pow⟩

/-- **Baumslag's (1959) Nilpotency Criterion for Standard Restricted Wreath Products**. -/
theorem wreathProduct_isNilpotent_iff_baumslag {A : Type u} {H : Type v}
    [Group A] [Group H] [Nontrivial A] [Nontrivial H] :
    Group.IsNilpotent (standardRestrictedWreathGroup A H) ↔
      ∃ p : ℕ, p.Prime ∧ Group.IsNilpotent A ∧ IsPGroup p A ∧
        (∃ e : ℕ, ∀ a : A, a ^ (p ^ e) = 1) ∧ Finite H ∧ IsPGroup p H := by
  refine ⟨fun hNil ↦ ?_, ?_⟩
  · have hNilA : Group.IsNilpotent A := Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective
      (RestrictedWreathProduct.single_injective (A := A) (Γ := H) (I := H) (1 : H))).symm
    have hFinH : Finite H := by
      by_contra hInf; have _ : Infinite H := not_finite_iff_infinite.mp hInf
      exact Group.IsNilpotent.center_ne_bot (G := standardRestrictedWreathGroup A H)
        center_standardRestrictedWreathGroup_eq_bot_of_infinite
    have hcard_gt : 1 < Nat.card H := Finite.one_lt_card
    let p := (Nat.card H).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega); have _ : Fact p.Prime := ⟨hp⟩
    let c := Group.nilpotencyClass (standardRestrictedWreathGroup A H)
    have hpow_p : ∀ a : A, a ^ (p ^ c) = 1 :=
      pow_prime_pow_eq_one_of_nilpotent_wreath hNil hp (Nat.minFac_dvd (Nat.card H))
    have hP_H : IsPGroup p H := by
      rw [isPGroup_iff_primeFactors_card_subset hp.ne_zero]
      intro q hq_mem; rcases Nat.mem_primeFactors.mp hq_mem with ⟨hq_prime, hq_dvd, _⟩
      have hpow_q := pow_prime_pow_eq_one_of_nilpotent_wreath hNil hq_prime hq_dvd
      obtain ⟨a₀, ha₀⟩ := exists_ne (1 : A)
      have hqp : q = p := by
        by_contra hne
        have hcop : (p ^ c).Coprime (q ^ c) := ((hp.coprime_iff_not_dvd.mpr fun h ↦
            hne ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp h).symm).pow_left c).pow_right c
        exact ha₀ (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd
          (orderOf_dvd_of_pow_eq_one (hpow_p a₀)) (orderOf_dvd_of_pow_eq_one (hpow_q a₀)))))
      subst hqp; exact Nat.mem_primeFactors.mpr ⟨hp, dvd_rfl, hp.ne_zero⟩
    exact ⟨p, hp, hNilA, isPGroup_iff_pow_pow_eq_one.mpr fun a ↦ ⟨c, hpow_p a⟩, ⟨c, hpow_p⟩,
      hFinH, hP_H⟩
  · rintro ⟨p, hp, hNilA, _, ⟨e, he⟩, hFinH, hP_H⟩
    have _ : Fact p.Prime := ⟨hp⟩; have _ : Finite H := hFinH
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p) (G := H)).mp hP_H
    have _ : Group.IsNilpotent (unrestrictedWreathGroup A H H) :=
      isNilpotent_of_hasPCentralFiltration (exists_pCentralFiltration_unrestrictedWreath
        (hasPCentralFiltration_of_nilpotent_pow hNilA he) k hk)
    exact Group.nilpotent_of_mulEquiv (restrictedEquivUnrestricted (A := A) (H := H) (X := H)).symm

/-- **Baumslag's (1959) Nilpotency Criterion for Unrestricted Standard Wreath Products**. -/
theorem unrestrictedWreathProduct_isNilpotent_iff_baumslag {A : Type u} {H : Type v}
    [Group A] [Group H] [Nontrivial A] [Nontrivial H] :
    Group.IsNilpotent (unrestrictedWreathGroup A H H) ↔
      ∃ p : ℕ, p.Prime ∧ Group.IsNilpotent A ∧ IsPGroup p A ∧
        (∃ e : ℕ, ∀ a : A, a ^ (p ^ e) = 1) ∧ Finite H ∧ IsPGroup p H := by
  refine ⟨fun _ ↦ wreathProduct_isNilpotent_iff_baumslag.mp (Group.nilpotent_of_mulEquiv
    (MonoidHom.ofInjective
      (restrictedToUnrestrictedHom_injective (A := A) (H := H) (X := H))).symm), ?_⟩
  rintro ⟨p, hp, hNilA, hPA, he, hFinH, hPH⟩; have _ : Finite H := hFinH
  have _ : Group.IsNilpotent (standardRestrictedWreathGroup A H) :=
    wreathProduct_isNilpotent_iff_baumslag.mpr ⟨p, hp, hNilA, hPA, he, hFinH, hPH⟩
  exact Group.nilpotent_of_mulEquiv (restrictedEquivUnrestricted (A := A) (H := H) (X := H))

/-- Positive witness: `(ℤ/4ℤ) ≀ (ℤ/2ℤ)` is nilpotent. -/
theorem baumslag_witness_nilpotent_zmod4_zmod2 : Group.IsNilpotent
      (standardRestrictedWreathGroup (Multiplicative (ZMod 4)) (Multiplicative (ZMod 2))) := by
  have _ : Nontrivial (Multiplicative (ZMod 4)) := ⟨⟨1, Multiplicative.ofAdd 1, fun h ↦
    (by decide : (0 : ZMod 4) ≠ 1) (congrArg Multiplicative.toAdd h)⟩⟩
  rw [wreathProduct_isNilpotent_iff_baumslag]
  have h4 : ∀ a : Multiplicative (ZMod 4), a ^ (2 ^ 2) = 1 := fun a ↦ Multiplicative.toAdd.injective
    (by change (2 ^ 2 : ℕ) • a.toAdd = 0; generalize a.toAdd = x; fin_cases x <;> decide)
  have h2 : ∀ h : Multiplicative (ZMod 2), h ^ (2 ^ 1) = 1 := fun h ↦ Multiplicative.toAdd.injective
    (by change (2 ^ 1 : ℕ) • h.toAdd = 0; generalize h.toAdd = x; fin_cases x <;> decide)
  exact ⟨2, Nat.prime_two, inferInstance, isPGroup_iff_pow_pow_eq_one.mpr fun a ↦ ⟨2, h4 a⟩,
    ⟨2, h4⟩, inferInstance, isPGroup_iff_pow_pow_eq_one.mpr fun h ↦ ⟨1, h2 h⟩⟩

/-- Negative sharpness witness: `ℤ ≀ (ℤ/2ℤ)` is not nilpotent. -/
theorem baumslag_sharpness_not_nilpotent_int_zmod2 : ¬ Group.IsNilpotent
    (standardRestrictedWreathGroup (Multiplicative ℤ) (Multiplicative (ZMod 2))) := fun hNil ↦ by
  obtain ⟨p, hp, _, hPA, _, _, _⟩ := wreathProduct_isNilpotent_iff_baumslag.mp hNil
  obtain ⟨k, hk⟩ := isPGroup_iff_pow_pow_eq_one.mp hPA (Multiplicative.ofAdd (1 : ℤ))
  exact pow_ne_zero k hp.ne_zero (Int.natCast_eq_zero.mp
    (by simpa using congrArg Multiplicative.toAdd hk))

/-- Negative sharpness witness: `(ℤ/2ℤ) ≀ (ℤ/3ℤ)` is not nilpotent (`2 ≠ 3`). -/
theorem baumslag_sharpness_not_nilpotent_zmod2_zmod3 : ¬ Group.IsNilpotent
    (standardRestrictedWreathGroup (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) := by
  intro hNil; obtain ⟨p, hp, _, hPA, _, _, hPH⟩ := wreathProduct_isNilpotent_iff_baumslag.mp hNil
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨kA, hkA⟩ := (IsPGroup.iff_card (p := p) (G := Multiplicative (ZMod 2))).mp hPA
  obtain ⟨kH, hkH⟩ := (IsPGroup.iff_card (p := p) (G := Multiplicative (ZMod 3))).mp hPH
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hkA hkH
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hkA ▸ dvd_pow_self p (by intro h0; rw [h0, pow_zero] at hkA; omega))
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    (hkH ▸ dvd_pow_self p (by intro h0; rw [h0, pow_zero] at hkH; omega))
  omega

/-- Negative sharpness witness: `(ℤ/2ℤ) ≀ ℤ` is not nilpotent (`ℤ` is infinite). -/
theorem baumslag_sharpness_not_nilpotent_zmod2_int : ¬ Group.IsNilpotent
    (standardRestrictedWreathGroup (Multiplicative (ZMod 2)) (Multiplicative ℤ)) := fun hNil ↦
  let ⟨_, _, _, _, _, _, _⟩ := wreathProduct_isNilpotent_iff_baumslag.mp hNil
  not_finite (Multiplicative ℤ)
end BaumslagCriterion
/-! ### 5. The Lamplighter Group: Presentation, Exponential Growth, and Torsion -/
section Lamplighter
open scoped Pointwise commutatorElement
private abbrev Z2 := Multiplicative (ZMod 2)

private abbrev MZ := Multiplicative ℤ

private abbrev Lamplighter := standardRestrictedWreathGroup Z2 MZ

private noncomputable def lampGen : Lamplighter :=
  RestrictedWreathProduct.single (1 : MZ) (Multiplicative.ofAdd (1 : ZMod 2))

private def shiftGen : Lamplighter := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))

private noncomputable def lampAt (i : ℤ) : Lamplighter :=
  RestrictedWreathProduct.single (Multiplicative.ofAdd i) (Multiplicative.ofAdd (1 : ZMod 2))

private lemma zmod2_eq_zero_or_one : ∀ u : ZMod 2, u = 0 ∨ u = 1
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma lampGen_sq : lampGen ^ 2 = 1 := by
  rw [lampGen, ← map_pow, show (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 from
    Multiplicative.toAdd.injective (by decide), map_one]

private lemma shiftGen_zpow_conj_lampGen (i : ℤ) :
    shiftGen ^ i * lampGen * shiftGen ^ (-i) = lampAt i := by
  rw [zpow_neg, show shiftGen ^ i = SemidirectProduct.inr (Multiplicative.ofAdd i) by
    rw [shiftGen, ← map_zpow]; exact congrArg _ (Multiplicative.toAdd.injective (by simp)),
    lampGen, RestrictedWreathProduct.inr_conj_single, smul_eq_mul, mul_one, lampAt]

private lemma commute_lampAt (i j : ℤ) : Commute (lampAt i) (lampAt j) :=
  if h : i = j then h ▸ Commute.refl _ else RestrictedWreathProduct.commute_single_of_ne
    (fun heq ↦ h (Multiplicative.ofAdd.injective heq)) _ _

private lemma lamplighter_gen_a_sq :
    (PresentedGroup.of (rels := PresentedGroup.lamplighterRelators) (0 : Fin 2)) ^ 2 = 1 := by
  have h1 : PresentedGroup.mk PresentedGroup.lamplighterRelators
      (FreeGroup.of (0 : Fin 2) ^ 2) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure (PresentedGroup.mem_lamplighterRelators_iff.mpr (Or.inl rfl)))
  simpa [PresentedGroup.of] using h1

private lemma lamplighter_conj_comm (i j : ℤ) :
    let a := PresentedGroup.of (rels := PresentedGroup.lamplighterRelators) (0 : Fin 2)
    let b := PresentedGroup.of (rels := PresentedGroup.lamplighterRelators) (1 : Fin 2)
    Commute (b ^ i * a * b ^ (-i)) (b ^ j * a * b ^ (-j)) := by
  intro a b
  have hsucc : ∀ k : ℕ, Commute a (b ^ (k + 1) * a * (b ^ (k + 1))⁻¹) := fun k ↦ by
    have h1 : PresentedGroup.mk PresentedGroup.lamplighterRelators
        ⁅FreeGroup.of (0 : Fin 2),
          FreeGroup.of (1 : Fin 2) ^ (k + 1) * FreeGroup.of (0 : Fin 2) *
            (FreeGroup.of (1 : Fin 2) ^ (k + 1))⁻¹⁆ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure
        (PresentedGroup.mem_lamplighterRelators_iff.mpr (Or.inr ⟨k + 1, Nat.succ_pos k, rfl⟩)))
    simp only [map_commutatorElement, map_mul, map_inv, map_pow] at h1
    exact commutatorElement_eq_one_iff_mul_comm.mp h1
  have hstep : ∀ {u v : ℤ}, u < v → Commute (b ^ u * a * b ^ (-u)) (b ^ v * a * b ^ (-v)) := by
    intro u v huv; let k : ℕ := (v - u).toNat - 1
    have hc' : Commute a (b ^ (v - u) * a * b ^ (-(v - u))) := by
      rw [show v - u = ((k + 1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_neg, zpow_natCast]
      exact hsucc k
    have heq : b ^ u * (b ^ (v - u) * a * b ^ (-(v - u))) * b ^ (-u) = b ^ v * a * b ^ (-v) := by
      rw [show b ^ u * (b ^ (v - u) * a * b ^ (-(v - u))) * b ^ (-u) =
          (b ^ u * b ^ (v - u)) * a * (b ^ (-(v - u)) * b ^ (-u)) by group,
        ← zpow_add, ← zpow_add, show u + (v - u) = v by omega, show -(v - u) + -u = -v by omega]
    rw [← heq, commute_iff_eq]; calc
      _ = b ^ u * (a * (b ^ (v - u) * a * b ^ (-(v - u)))) * b ^ (-u) := by group
      _ = b ^ u * ((b ^ (v - u) * a * b ^ (-(v - u))) * a) * b ^ (-u) := by rw [hc'.eq]
      _ = _ := by group
  rcases lt_trichotomy i j with h | rfl | h
  · exact hstep h
  · exact Commute.refl _
  · exact (hstep h).symm

private noncomputable def lamplighterToWreath :
    PresentedGroup PresentedGroup.lamplighterRelators →* Lamplighter :=
  PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i = 0 then lampGen else shiftGen) <| by
    intro r hr
    have h0 : FreeGroup.lift (fun i : Fin 2 ↦ if i = 0 then lampGen else shiftGen)
        (FreeGroup.of 0) = lampGen := by simp
    have h1 : FreeGroup.lift (fun i : Fin 2 ↦ if i = 0 then lampGen else shiftGen)
        (FreeGroup.of 1) = shiftGen := by simp
    rcases PresentedGroup.mem_lamplighterRelators_iff.mp hr with rfl | ⟨k, _, rfl⟩
    · rw [map_pow, h0]; exact lampGen_sq
    · simp only [map_commutatorElement, map_mul, map_inv, map_pow, h0, h1]
      have hshift : shiftGen ^ k * lampGen * (shiftGen ^ k)⁻¹ = lampAt (k : ℤ) := by
        have h := shiftGen_zpow_conj_lampGen (k : ℤ)
        rwa [zpow_natCast, zpow_neg, zpow_natCast] at h
      rw [hshift, show lampGen = lampAt 0 from rfl]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (commute_lampAt 0 k).eq

private noncomputable def wreathToLamplighter :
    Lamplighter →* PresentedGroup PresentedGroup.lamplighterRelators :=
  by
    let a : PresentedGroup PresentedGroup.lamplighterRelators := PresentedGroup.of (0 : Fin 2)
    let b : PresentedGroup PresentedGroup.lamplighterRelators := PresentedGroup.of (1 : Fin 2)
    let ai : MZ → PresentedGroup PresentedGroup.lamplighterRelators :=
      fun i ↦ b ^ i.toAdd * a * b ^ (-i.toAdd)
    have hai_sq : ∀ i : MZ, ai i * ai i = 1 := fun i ↦ by
      have ha2 : a * a = 1 := by simpa [sq] using lamplighter_gen_a_sq
      calc ai i * ai i = b ^ i.toAdd * (a * a) * b ^ (-i.toAdd) := by simp only [ai]; group
        _ = 1 := by rw [ha2]; group
    let φ : MZ → Z2 →* PresentedGroup PresentedGroup.lamplighterRelators := fun i ↦
      { toFun := fun x ↦ if x.toAdd = 0 then 1 else ai i, map_one' := by simp
        map_mul' := fun x y ↦ by
          rcases zmod2_eq_zero_or_one x.toAdd with hx | hx <;>
            rcases zmod2_eq_zero_or_one y.toAdd with hy | hy <;>
            simp [hx, hy, toAdd_mul, hai_sq i, show (1 : ZMod 2) ≠ 0 by decide,
              show (1 : ZMod 2) + 1 = 0 by decide] }
    let ψ : MZ →* PresentedGroup PresentedGroup.lamplighterRelators :=
      { toFun := fun z ↦ b ^ z.toAdd
        map_one' := by simp
        map_mul' := fun _ _ ↦ by simp [zpow_add] }
    refine (RestrictedWreathProduct.homEquiv (A := Z2) (Γ := MZ) (I := MZ)
      (PresentedGroup PresentedGroup.lamplighterRelators)).symm ⟨(φ, ψ), ?_, ?_⟩
    · intro i j _ x y
      change Commute (if x.toAdd = 0 then 1 else ai i) (if y.toAdd = 0 then 1 else ai j)
      split_ifs <;> first | exact Commute.one_left _ | exact Commute.one_right _ |
        exact lamplighter_conj_comm i.toAdd j.toAdd
    · intro γ i x
      change b ^ γ.toAdd * (if x.toAdd = 0 then 1 else ai i) * (b ^ γ.toAdd)⁻¹ =
        if x.toAdd = 0 then 1 else ai (γ • i)
      split_ifs <;> [group; (simp only [ai, smul_eq_mul, toAdd_mul, zpow_add, zpow_neg]; group)]

private lemma lamplighterToWreath_of_zero :
    lamplighterToWreath (PresentedGroup.of (0 : Fin 2)) = lampGen := by simp [lamplighterToWreath]

private lemma lamplighterToWreath_of_one :
    lamplighterToWreath (PresentedGroup.of (1 : Fin 2)) = shiftGen := by simp [lamplighterToWreath]

/-- **Lamplighter Presentation Isomorphism**:
`PresentedGroup PresentedGroup.lamplighterRelators ≃* (ℤ/2ℤ) ≀ ℤ`. -/
noncomputable def lamplighterPresentedMulEquiv :
    PresentedGroup PresentedGroup.lamplighterRelators ≃*
      standardRestrictedWreathGroup (Multiplicative (ZMod 2)) (Multiplicative ℤ) :=
  { toFun := lamplighterToWreath, invFun := wreathToLamplighter
    map_mul' := map_mul lamplighterToWreath
    left_inv := fun g ↦ DFunLike.congr_fun (show wreathToLamplighter.comp lamplighterToWreath =
        MonoidHom.id (PresentedGroup PresentedGroup.lamplighterRelators) from
      QuotientGroup.monoidHom_ext _ (FreeGroup.ext_hom _ _ fun i ↦ by
        fin_cases i
        · change wreathToLamplighter (lamplighterToWreath (PresentedGroup.of (0 : Fin 2))) =
            PresentedGroup.of (0 : Fin 2)
          rw [lamplighterToWreath_of_zero, lampGen, wreathToLamplighter,
            RestrictedWreathProduct.homEquiv_symm_single]; simp [show (1 : ZMod 2) ≠ 0 by decide]
        · change wreathToLamplighter (lamplighterToWreath (PresentedGroup.of (1 : Fin 2))) =
            PresentedGroup.of (1 : Fin 2)
          rw [lamplighterToWreath_of_one, shiftGen, wreathToLamplighter,
            RestrictedWreathProduct.homEquiv_symm_inr]; simp)) g
    right_inv := fun w ↦ DFunLike.congr_fun (show lamplighterToWreath.comp wreathToLamplighter =
        MonoidHom.id Lamplighter by
      apply (RestrictedWreathProduct.homEquiv Lamplighter).injective; apply Subtype.ext
      apply Prod.ext
      · funext i
        rw [RestrictedWreathProduct.homEquiv_apply_fst, RestrictedWreathProduct.homEquiv_apply_fst]
        refine MonoidHom.ext fun x ↦ ?_; simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        rcases zmod2_eq_zero_or_one x.toAdd with hx | hx
        · have hx1 : x = 1 := Multiplicative.toAdd.injective hx; simp [hx1]
        · rw [show x = Multiplicative.ofAdd (1 : ZMod 2) from Multiplicative.toAdd.injective hx,
            wreathToLamplighter, RestrictedWreathProduct.homEquiv_symm_single]
          simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
            show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, map_mul, map_zpow,
            lamplighterToWreath_of_zero, lamplighterToWreath_of_one]
          rw [shiftGen_zpow_conj_lampGen, lampAt, ofAdd_toAdd]
      · rw [RestrictedWreathProduct.homEquiv_apply_snd, RestrictedWreathProduct.homEquiv_apply_snd]
        refine MonoidHom.ext fun z ↦ ?_; simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        rw [wreathToLamplighter, RestrictedWreathProduct.homEquiv_symm_inr]
        change lamplighterToWreath ((PresentedGroup.of (1 : Fin 2)) ^ z.toAdd) = _
        rw [map_zpow, lamplighterToWreath_of_one, shiftGen, ← map_zpow]
        exact congrArg _ (Multiplicative.toAdd.injective (by simp))) w }

/-- Evaluation of `lamplighterPresentedMulEquiv` on a free-group word `w`. -/
theorem lamplighterPresentedMulEquiv_mk (w : FreeGroup (Fin 2)) :
    lamplighterPresentedMulEquiv (PresentedGroup.mk PresentedGroup.lamplighterRelators w) =
      FreeGroup.lift (fun i : Fin 2 ↦
        if i = 0 then RestrictedWreathProduct.single (1 : Multiplicative ℤ)
          (Multiplicative.ofAdd (1 : ZMod 2))
        else SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))) w := by
  change (lamplighterToWreath.comp (PresentedGroup.mk PresentedGroup.lamplighterRelators)) w = _
  refine DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun i ↦ ?_) w
  fin_cases i
  · simpa [PresentedGroup.of, lampGen] using lamplighterToWreath_of_zero
  · simpa [PresentedGroup.of, shiftGen] using lamplighterToWreath_of_one

/-- Image of the lamp generator `0` under `lamplighterPresentedMulEquiv`. -/
@[simp] theorem lamplighterPresentedMulEquiv_of_zero :
    lamplighterPresentedMulEquiv (PresentedGroup.of (0 : Fin 2)) =
      RestrictedWreathProduct.single (1 : Multiplicative ℤ) (Multiplicative.ofAdd (1 : ZMod 2)) :=
  lamplighterToWreath_of_zero

/-- Image of the shift generator `1` under `lamplighterPresentedMulEquiv`. -/
@[simp] theorem lamplighterPresentedMulEquiv_of_one :
    lamplighterPresentedMulEquiv (PresentedGroup.of (1 : Fin 2)) =
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := lamplighterToWreath_of_one

/-- Inverse image of a single-coordinate lamp element under `lamplighterPresentedMulEquiv`. -/
@[simp] theorem lamplighterPresentedMulEquiv_symm_single (i : Multiplicative ℤ)
    (x : Multiplicative (ZMod 2)) :
    lamplighterPresentedMulEquiv.symm (RestrictedWreathProduct.single i x) =
      if x.toAdd = 0 then 1
      else PresentedGroup.of (1 : Fin 2) ^ i.toAdd * PresentedGroup.of (0 : Fin 2) *
        PresentedGroup.of (1 : Fin 2) ^ (-i.toAdd) := by
  change wreathToLamplighter (RestrictedWreathProduct.single i x) = _
  rw [wreathToLamplighter, RestrictedWreathProduct.homEquiv_symm_single]; rfl

/-- Inverse image of the nontrivial lamp element at coordinate `i` under
`lamplighterPresentedMulEquiv`. -/
theorem lamplighterPresentedMulEquiv_symm_single_one (i : Multiplicative ℤ) :
    lamplighterPresentedMulEquiv.symm
        (RestrictedWreathProduct.single i (Multiplicative.ofAdd (1 : ZMod 2))) =
      PresentedGroup.of (1 : Fin 2) ^ i.toAdd * PresentedGroup.of (0 : Fin 2) *
        PresentedGroup.of (1 : Fin 2) ^ (-i.toAdd) := by
  simp

/-- Inverse image of a shift element under `lamplighterPresentedMulEquiv`. -/
@[simp] theorem lamplighterPresentedMulEquiv_symm_inr (z : Multiplicative ℤ) :
    lamplighterPresentedMulEquiv.symm (SemidirectProduct.inr z) =
      PresentedGroup.of (1 : Fin 2) ^ z.toAdd := by
  change wreathToLamplighter (SemidirectProduct.inr z) = _
  rw [wreathToLamplighter, RestrictedWreathProduct.homEquiv_symm_inr]; rfl

/-- The lamplighter group `(ℤ/2ℤ) ≀ ℤ` is not finitely presented. -/
theorem lamplighterGroup_not_isFinitelyPresented : ¬ Group.IsFinitelyPresented
      (standardRestrictedWreathGroup (Multiplicative (ZMod 2)) (Multiplicative ℤ)) := fun _ ↦
  PresentedGroup.not_isFinitelyPresented_lamplighterRelators
    (Group.IsFinitelyPresented.equiv lamplighterPresentedMulEquiv.symm)

private noncomputable def lampBoolWord (w : List Bool) : Lamplighter :=
  (w.map fun b ↦ cond b (lampGen * shiftGen) shiftGen).prod

private lemma lampBoolWord_injective : Function.Injective lampBoolWord := by
  have hstep_r : ∀ b : Bool, (cond b (lampGen * shiftGen) shiftGen).right =
      Multiplicative.ofAdd (1 : ℤ) := fun b ↦ by
    cases b <;> dsimp only [cond] <;> [rfl; (rw [restrictedWreathGroup_mul_right, lampGen,
      RestrictedWreathProduct.right_single, one_mul]; rfl)]
  have hright : ∀ w : List Bool, (lampBoolWord w).right = Multiplicative.ofAdd (w.length : ℤ) := by
    intro w
    induction w with
    | nil => rfl
    | cons b u ih =>
      simp only [lampBoolWord, List.map_cons, List.prod_cons, restrictedWreathGroup_mul_right,
        List.length_cons, Nat.cast_succ]
      change (cond b (lampGen * shiftGen) shiftGen).right * (lampBoolWord u).right = _
      rw [hstep_r, ih, ← ofAdd_add, add_comm]
  have hstep_l : ∀ (b : Bool) (u : List Bool) (i : ℤ),
      ((lampBoolWord (b :: u)).left : MZ → Z2) (Multiplicative.ofAdd i) =
        (if b = true ∧ i = 0 then Multiplicative.ofAdd (1 : ZMod 2) else 1) *
        ((lampBoolWord u).left : MZ → Z2) (Multiplicative.ofAdd (i - 1)) := fun b u i ↦ by
    change ((cond b (lampGen * shiftGen) shiftGen * lampBoolWord u).left : MZ → Z2) _ = _
    rw [restrictedWreathGroup_mul_left_apply, hstep_r,
      show (Multiplicative.ofAdd (1 : ℤ))⁻¹ • Multiplicative.ofAdd i = Multiplicative.ofAdd (i - 1)
        from Multiplicative.toAdd.injective (by simp [sub_eq_add_neg, add_comm])]
    cases b <;> dsimp only [cond]
    · simp; rfl
    · rw [restrictedWreathGroup_mul_left_apply, lampGen, RestrictedWreathProduct.left_single]
      by_cases hi : i = 0
      · subst hi; simp [RestrictedBase.single_apply_self]; rfl
      · have hne : Multiplicative.ofAdd i ≠ (1 : MZ) :=
          fun h ↦ hi (by simpa using congrArg Multiplicative.toAdd h)
        simp [hi, RestrictedBase.single_apply_of_ne hne]; rfl
  have hneg : ∀ (w : List Bool) {i : ℤ}, i < 0 →
      ((lampBoolWord w).left : MZ → Z2) (Multiplicative.ofAdd i) = 1 := fun w ↦ by
    induction w with
    | nil => exact fun _ ↦ rfl
    | cons b u ih =>
      intro i hi; rw [hstep_l, ih (by omega), ite_eq_right_iff.mpr (by omega), one_mul]
  intro w₁; induction w₁ with
  | nil =>
    intro w₂ h; have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) h
    simp only [Function.comp_apply, hright, List.length_nil, Nat.cast_zero, toAdd_ofAdd] at hr
    exact (List.eq_nil_of_length_eq_zero (Int.ofNat.inj hr.symm)).symm
  | cons b₁ u₁ ih =>
    rintro (_ | ⟨b₂, u₂⟩) h
    · have hr := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) h
      simp only [Function.comp_apply, hright, List.length_cons, List.length_nil, Nat.cast_succ,
        Nat.cast_zero, toAdd_ofAdd] at hr; omega
    · have h0 : ∀ (b : Bool) (u : List Bool), ((lampBoolWord (b :: u)).left : MZ → Z2) 1 =
          if b = true then Multiplicative.ofAdd (1 : ZMod 2) else 1 := fun b u ↦ by
        rw [show (1 : MZ) = Multiplicative.ofAdd (0 : ℤ) from rfl, hstep_l, hneg u (by omega)]; simp
      have hcoord : (if b₁ = true then Multiplicative.ofAdd (1 : ZMod 2) else 1) =
          if b₂ = true then Multiplicative.ofAdd (1 : ZMod 2) else 1 := by
        rw [← h0 b₁ u₁, ← h0 b₂ u₂, h]
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> try rfl
        · exact False.elim ((by decide : (0 : ZMod 2) ≠ 1) (congrArg Multiplicative.toAdd hcoord))
        · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd hcoord))
      subst hb; simp only [lampBoolWord, List.map_cons, List.prod_cons] at h
      exact congrArg (List.cons b₁) (ih (mul_left_cancel h))

private lemma card_symmUnit_pow_ge_two_pow {S : Set Lamplighter} (hSfin : S.Finite) {k : ℕ}
    (hu : lampGen * shiftGen ∈ Group.symmUnit S ^ k) (hv : shiftGen ∈ Group.symmUnit S ^ k)
    (n : ℕ) : 2 ^ n ≤ Nat.card ↥(Group.symmUnit S ^ (k * n)) := by
  have hfin : (Group.symmUnit S ^ (k * n)).Finite := by
    have h1 : (Group.symmUnit S).Finite := (hSfin.union hSfin.inv).union (Set.finite_singleton 1)
    induction (k * n) with
    | zero => exact Set.finite_one
    | succ m ih => rw [pow_succ]; exact ih.mul h1
  have _ : Finite ↥(Group.symmUnit S ^ (k * n)) := hfin.to_subtype
  have hmem : ∀ w : List Bool, lampBoolWord w ∈ Group.symmUnit S ^ (k * w.length) := fun w ↦ by
    induction w with
    | nil => simp [lampBoolWord]
    | cons b u ih =>
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm, pow_add]
      exact Set.mul_mem_mul (by cases b with | false => exact hv | true => exact hu) ih
  let emb : (Fin n → Bool) → ↥(Group.symmUnit S ^ (k * n)) := fun f ↦
    ⟨lampBoolWord (List.ofFn f), by simpa using hmem (List.ofFn f)⟩
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    Nat.card_le_card_of_injective emb fun _ _ h ↦
      List.ofFn_injective (lampBoolWord_injective (congrArg Subtype.val h))

/-- **Explicit Exponential Growth Bound for the Lamplighter Group**: on `S₀ = {a * t, t}`,
`S₀` generates `L` and `2 ^ n ≤ Nat.card ↥(Group.symmUnit S₀ ^ n)` for all `n`. -/
theorem lamplighterGroup_wordGrowth_ge_two_pow (n : ℕ) :
    let L := standardRestrictedWreathGroup (Multiplicative (ZMod 2)) (Multiplicative ℤ)
    let a : L := RestrictedWreathProduct.single (1 : Multiplicative ℤ)
      (Multiplicative.ofAdd (1 : ZMod 2))
    let t : L := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
    let S₀ : Set L := {a * t, t}
    Subgroup.closure S₀ = ⊤ ∧ 2 ^ n ≤ Nat.card ↥(Group.symmUnit S₀ ^ n) := by
  intro L a t S₀
  have h1S : a * t ∈ S₀ := Set.mem_insert _ _; have h2S : t ∈ S₀ := by simp [S₀]
  have hgen : Subgroup.closure S₀ = ⊤ := by
    have ht_mem : t ∈ Subgroup.closure S₀ := Subgroup.subset_closure h2S
    have ha_mem : a ∈ Subgroup.closure S₀ := by
      simpa [mul_assoc] using Subgroup.mul_mem _ (Subgroup.subset_closure h1S)
        (Subgroup.inv_mem _ ht_mem)
    have hmem_of : ∀ i : Fin 2, lamplighterPresentedMulEquiv
        (PresentedGroup.mk PresentedGroup.lamplighterRelators (FreeGroup.of i)) ∈
          Subgroup.closure S₀
      | ⟨0, _⟩ => by rwa [show lamplighterPresentedMulEquiv _ = a from lamplighterToWreath_of_zero]
      | ⟨1, _⟩ => by rwa [show lamplighterPresentedMulEquiv _ = t from lamplighterToWreath_of_one]
    rw [eq_top_iff]; intro x _; rw [← lamplighterPresentedMulEquiv.apply_symm_apply x]
    obtain ⟨w, hw⟩ := Quot.exists_rep (lamplighterPresentedMulEquiv.symm x); rw [← hw]
    change lamplighterPresentedMulEquiv
      (PresentedGroup.mk PresentedGroup.lamplighterRelators w) ∈ _
    refine FreeGroup.induction_on w (Subgroup.one_mem _) hmem_of
      (fun i _ ↦ by rw [map_inv, map_inv]; exact Subgroup.inv_mem _ (hmem_of i))
      (fun _ _ h₁ h₂ ↦ by rw [map_mul, map_mul]; exact Subgroup.mul_mem _ h₁ h₂)
  refine ⟨hgen, ?_⟩
  simpa [one_mul] using card_symmUnit_pow_ge_two_pow (k := 1)
    ((Set.finite_singleton t).insert (a * t))
    (by rw [pow_one]; exact Group.subset_symmUnit _ h1S)
    (by rw [pow_one]; exact Group.subset_symmUnit _ h2S) n

/-- **Generating-Set-Independent Exponential Word Growth of the Lamplighter Group**. -/
theorem lamplighterGroup_exponential_wordGrowth :
    let L := standardRestrictedWreathGroup (Multiplicative (ZMod 2)) (Multiplicative ℤ)
    ∀ S : Finset L, Subgroup.closure (S : Set L) = ⊤ →
      ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℕ, 2 ^ n ≤ Nat.card ↥(Group.symmUnit (S : Set L) ^ (k * n)) := by
  intro L S hS
  obtain ⟨k₁, hk₁⟩ := (Group.mem_closure_iff_exists_mem_symmUnit_pow (A := (S : Set L))).mp
    (hS.symm ▸ Subgroup.mem_top (lampGen * shiftGen))
  obtain ⟨k₂, hk₂⟩ := (Group.mem_closure_iff_exists_mem_symmUnit_pow (A := (S : Set L))).mp
    (hS.symm ▸ Subgroup.mem_top shiftGen)
  let k := max (max k₁ k₂) 1
  exact ⟨k, le_max_right _ _, fun n ↦ card_symmUnit_pow_ge_two_pow S.finite_toSet
    (Group.symmUnit_pow_mono (le_trans (le_max_left _ _) (le_max_left _ _)) hk₁)
    (Group.symmUnit_pow_mono (le_trans (le_max_right _ _) (le_max_left _ _)) hk₂) n⟩

/-- **Comprehensive Structural Package for the Lamplighter Group** `L = (ℤ/2ℤ) ≀ ℤ`. -/
theorem lamplighterGroup_solvable_notFinitelyPresented_torsion :
    let L := standardRestrictedWreathGroup (Multiplicative (ZMod 2)) (Multiplicative ℤ)
    Group.FG L ∧ Group.IsSolvable L ∧ Group.derivedLength L = 2 ∧
      Subgroup.derivedSeries L 2 = ⊥ ∧ Subgroup.derivedSeries L 1 ≠ ⊥ ∧
      ¬ Group.IsFinitelyPresented L ∧
      (∀ S : Finset L, Subgroup.closure (S : Set L) = ⊤ →
        ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℕ, 2 ^ n ≤ Nat.card ↥(Group.symmUnit (S : Set L) ^ (k * n))) ∧
      ¬ Group.IsNilpotent L ∧ ¬ Group.IsPolycyclic L ∧
      ¬ IsMulTorsionFree L ∧ ¬ IsMulTorsion L ∧
      (∃ B : Subgroup L, B.Normal ∧ Infinite B ∧ ∀ x ∈ B, x ^ 2 = 1) ∧
      (∃ t : L, orderOf t = 0) := by
  intro L
  have hSolv : Group.IsSolvable L := restrictedWreathGroup_isSolvable
  have hdl : Group.derivedLength L = 2 := by
    rw [standardRestrictedWreathGroup_derivedLength_add_one,
      (Group.derivedLength_eq_one_iff (G := Multiplicative (ZMod 2))).mpr
        ⟨inferInstance, inferInstance⟩]
  have hnotTF : ¬ IsMulTorsionFree L := fun _ ↦ by
    have hcoord := congrFun (congrArg (fun w : L ↦ (w.left : MZ → Z2))
      ((pow_eq_one_iff.mp lampGen_sq).resolve_right (by decide))) 1
    simp [lampGen, RestrictedWreathProduct.left_single, RestrictedBase.single_apply_self] at hcoord
  have hshift_ord : orderOf (shiftGen : L) = 0 := orderOf_eq_zero_iff.mpr fun hfin ↦ by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hpow' : shiftGen ^ n = SemidirectProduct.inr (Multiplicative.ofAdd (n : ℤ)) := by
      rw [shiftGen, ← map_pow]; exact congrArg _ (Multiplicative.toAdd.injective (by simp))
    have hadd : (n : ℤ) = 0 :=
      congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) (hpow'.symm.trans hpow)
    omega
  let B : Subgroup L := (SemidirectProduct.rightHom : L →* MZ).ker
  have hB_inf : Infinite B := Infinite.of_injective
    (fun i : ℤ ↦ (⟨lampAt i, RestrictedWreathProduct.right_single _ _⟩ : B)) fun i j hij ↦ by
      by_contra hne
      have h2 := congrFun (congrArg (fun w : L ↦ (w.left : MZ → Z2)) (congrArg Subtype.val hij))
        (Multiplicative.ofAdd i)
      simp only [lampAt, RestrictedWreathProduct.left_single, RestrictedBase.single_apply_self,
        RestrictedBase.single_apply_of_ne (fun h ↦ hne (Multiplicative.ofAdd.injective h))] at h2
      exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd h2)
  have hB_sq : ∀ x ∈ B, x ^ 2 = 1 := fun x hx ↦ by
    have hxr : x.right = 1 := hx; rw [sq]
    refine SemidirectProduct.ext (RestrictedBase.ext fun i ↦ ?_)
      (by rw [restrictedWreathGroup_mul_right, hxr, mul_one]; rfl)
    rw [restrictedWreathGroup_mul_left_apply, hxr, inv_one, one_smul]
    apply Multiplicative.toAdd.injective
    change ((x.left : MZ → Z2) i).toAdd + ((x.left : MZ → Z2) i).toAdd = 0
    rcases zmod2_eq_zero_or_one ((x.left : MZ → Z2) i).toAdd with h | h <;> rw [h] <;> decide
  have hnotPoly : ¬ Group.IsPolycyclic L := fun _ ↦ by
    have _ : Group.IsPolycyclic B := Group.IsPolycyclic.subgroup B
    obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG B)
    let suppSet : Finset MZ := hSfin.toFinset.biUnion fun s ↦ s.1.left.support
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset suppSet
    have hmem_one : ∀ y ∈ Subgroup.closure S, (y.1.left : MZ → Z2) z = 1 := fun y hy ↦ by
      induction hy using Subgroup.closure_induction with
      | mem s hs =>
        have hns : z ∉ s.1.left.support := fun hmem ↦
          hz (Finset.mem_biUnion.mpr ⟨s, hSfin.mem_toFinset.mpr hs, hmem⟩)
        exact not_not.mp (RestrictedBase.mem_support_iff.not.mp hns)
      | one => rfl
      | mul u v _ _ hu hv =>
        have hur : u.1.right = 1 := u.2
        change ((u.1 * v.1).left : MZ → Z2) z = 1
        rw [restrictedWreathGroup_mul_left_apply, hur, inv_one, one_smul, hu, hv, mul_one]
      | inv u _ hu =>
        have hur : u.1.right = 1 := u.2
        change (u.1⁻¹.left : MZ → Z2) z = 1
        rw [restrictedWreathGroup_inv_left_apply, hur, one_smul, hu, inv_one]
    let y₀ : B := ⟨RestrictedWreathProduct.single z (Multiplicative.ofAdd (1 : ZMod 2)),
      RestrictedWreathProduct.right_single _ _⟩
    have h1 := hmem_one y₀ (hS.symm ▸ Subgroup.mem_top y₀)
    simp only [y₀, RestrictedWreathProduct.left_single, RestrictedBase.single_apply_self] at h1
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd h1)
  have _ : Group.FG (PresentedGroup PresentedGroup.lamplighterRelators) :=
    PresentedGroup.fg_lamplighterRelators
  exact ⟨Group.fg_of_surjective lamplighterPresentedMulEquiv.surjective, hSolv, hdl,
    Group.derivedLength_le_iff.mp hdl.le, fun h1 ↦ by
      have := Group.derivedLength_le_iff.mpr h1; omega,
    lamplighterGroup_not_isFinitelyPresented, lamplighterGroup_exponential_wordGrowth,
    baumslag_sharpness_not_nilpotent_zmod2_int, hnotPoly, hnotTF,
    fun htors ↦ (orderOf_eq_zero_iff.mp hshift_ord) (htors shiftGen),
    ⟨B, inferInstance, hB_inf, hB_sq⟩, ⟨shiftGen, hshift_ord⟩⟩

end Lamplighter
end GroupTheory.WagnerKazhdanWreath
