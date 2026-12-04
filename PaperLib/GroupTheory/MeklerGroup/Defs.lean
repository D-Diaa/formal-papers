module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.GroupTheory.PGroup

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel

/-!
# Alternating Non-Edge Cocycle and the Baer–Lazard Mekler Group

This module constructs the alternating $(\mathbb{Z}/p\mathbb{Z})$-bilinear non-edge cocycle
$\omega_\Gamma$ associated to a simple graph $\Gamma = (V, E)$ and defines Mekler's group
$H_p(\Gamma)$ via the Baer–Lazard group law on finitely supported functions, together with its
$p$-group and exponent properties, canonical vertex and central commutator generators,
abelianization and center-inclusion homomorphisms, vertex support and support length, and
vertex-like elements.

## Main declarations

- `SimpleGraph.NonEdgePair`, `SimpleGraph.nonEdgePairEquivComplEdgeSet`,
  `SimpleGraph.mkNonEdgePair`: unordered non-edge pairs and complement edge-set equivalence.
- `SimpleGraph.orientedCross`, `SimpleGraph.nonEdgeCocycle`, `SimpleGraph.nonEdgeCocycleBilin`:
  `WellOrderingRel`-oriented cross-product and alternating non-edge cocycle $\omega_\Gamma$.
- `SimpleGraph.MeklerGroup`, `SimpleGraph.MeklerGroup.equivProd`,
  `SimpleGraph.MeklerGroup.instGroup`, `SimpleGraph.MeklerGroup.mul_comm_of_not_coprime`,
  `SimpleGraph.MeklerGroup.npow_eq`, `SimpleGraph.MeklerGroup.zpow_eq`,
  `SimpleGraph.MeklerGroup.isPGroup`, `SimpleGraph.MeklerGroup.exponent_dvd`,
  `SimpleGraph.MeklerGroup.exponent_eq`: Mekler's group $H_p(\Gamma)$, product equivalence,
  group and power laws, $p$-group, and exponent API.
- `SimpleGraph.MeklerGroup.gen`, `SimpleGraph.MeklerGroup.commGen`,
  `SimpleGraph.MeklerGroup.abelianizationHom`, `SimpleGraph.MeklerGroup.centerInclusionHom`:
  canonical vertex/commutator generators and abelianization/center-inclusion homomorphisms.
- `SimpleGraph.MeklerGroup.support`, `SimpleGraph.MeklerGroup.supportLength`: vertex support and
  support length.
- `SimpleGraph.MeklerGroup.IsVertexLike`, `SimpleGraph.MeklerGroup.isVertexLike_iff_exists_lt`,
  `SimpleGraph.MeklerGroup.gen_isVertexLike`, `SimpleGraph.MeklerGroup.ab_eq_zero_of_mem_center`,
  `SimpleGraph.MeklerGroup.not_isVertexLike_of_ab_eq_zero`: vertex-like elements, central
  vanishing, and nontrivial separation witnesses in $H_3(C_5)$.
-/

@[expose] public section

section NonEdgeCocycle

namespace SimpleGraph

variable {V : Type*} {p : ℕ}

/-- The subtype of unordered non-edge pairs
$\{e \in \mathrm{Sym2}(V) \mid \neg e.\mathrm{IsDiag} \land e \notin E(\Gamma)\}$ of $\Gamma$. -/
abbrev NonEdgePair (Γ : SimpleGraph V) : Type _ :=
  {e : Sym2 V // ¬ e.IsDiag ∧ e ∉ Γ.edgeSet}

/-- An unordered pair $e \in \mathrm{Sym2}(V)$ belongs to $\Gamma^c.\mathrm{edgeSet}$ if and only
if $e$ is non-diagonal and not an edge of $\Gamma$. -/
@[simp]
lemma mem_edgeSet_compl_iff {Γ : SimpleGraph V} {e : Sym2 V} :
    e ∈ Γᶜ.edgeSet ↔ ¬ e.IsDiag ∧ e ∉ Γ.edgeSet := by
  induction e using Sym2.ind with | _ u v =>
  simp [compl_adj]

/-- Canonical equivalence between `SimpleGraph.NonEdgePair` on $\Gamma$ and `SimpleGraph.edgeSet`
of the complement graph $\Gamma^c$. -/
def nonEdgePairEquivComplEdgeSet (Γ : SimpleGraph V) : NonEdgePair Γ ≃ Γᶜ.edgeSet where
  toFun e := ⟨e.1, mem_edgeSet_compl_iff.mpr e.2⟩
  invFun e := ⟨e.1, mem_edgeSet_compl_iff.mp e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding lemma for `SimpleGraph.nonEdgePairEquivComplEdgeSet`. -/
lemma nonEdgePairEquivComplEdgeSet_def (Γ : SimpleGraph V) :
    nonEdgePairEquivComplEdgeSet Γ =
      { toFun := fun e ↦ ⟨e.1, mem_edgeSet_compl_iff.mpr e.2⟩
        invFun := fun e ↦ ⟨e.1, mem_edgeSet_compl_iff.mp e.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

/-- Underlying unordered pair of `SimpleGraph.nonEdgePairEquivComplEdgeSet` applied to $e$. -/
@[simp]
lemma nonEdgePairEquivComplEdgeSet_coe (Γ : SimpleGraph V) (e : NonEdgePair Γ) :
    (nonEdgePairEquivComplEdgeSet Γ e : Sym2 V) = e.1 := rfl

/-- Underlying unordered pair of `SimpleGraph.nonEdgePairEquivComplEdgeSet.symm` applied to $e$. -/
@[simp]
lemma nonEdgePairEquivComplEdgeSet_symm_coe (Γ : SimpleGraph V) (e : Γᶜ.edgeSet) :
    ((nonEdgePairEquivComplEdgeSet Γ).symm e : Sym2 V) = e.1 := rfl

/-- Construct an unordered non-edge pair in `SimpleGraph.NonEdgePair` from two distinct
non-adjacent vertices $u \ne v$ in $\Gamma$. -/
def mkNonEdgePair {Γ : SimpleGraph V} {u v : V} (huv : u ≠ v) (hnadj : ¬ Γ.Adj u v) :
    NonEdgePair Γ :=
  ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv, Γ.mem_edgeSet.not.mpr hnadj⟩

/-- Definitional unfolding lemma for `SimpleGraph.mkNonEdgePair`. -/
lemma mkNonEdgePair_def {Γ : SimpleGraph V} {u v : V} (huv : u ≠ v) (hnadj : ¬ Γ.Adj u v) :
    mkNonEdgePair huv hnadj =
      ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv, Γ.mem_edgeSet.not.mpr hnadj⟩ := rfl

/-- Underlying unordered pair of `SimpleGraph.mkNonEdgePair`. -/
@[simp]
lemma mkNonEdgePair_coe {Γ : SimpleGraph V} {u v : V} (huv : u ≠ v) (hnadj : ¬ Γ.Adj u v) :
    (mkNonEdgePair huv hnadj : Sym2 V) = s(u, v) :=
  congrArg Subtype.val (mkNonEdgePair_def huv hnadj)

/-- `SimpleGraph.mkNonEdgePair` is symmetric in the two distinct non-adjacent vertices. -/
lemma mkNonEdgePair_symm {Γ : SimpleGraph V} {u v : V} (huv : u ≠ v) (hnadj : ¬ Γ.Adj u v) :
    mkNonEdgePair huv.symm (fun h ↦ hnadj h.symm) = mkNonEdgePair huv hnadj :=
  Subtype.ext Sym2.eq_swap

private lemma wellOrderingRel_swap_iff {u v : V} (hne : u ≠ v) :
    WellOrderingRel v u ↔ ¬ WellOrderingRel u v :=
  ⟨fun hvu huv ↦ asymm huv hvu, fun hnot ↦
    (trichotomous_of WellOrderingRel u v).resolve_left hnot |>.resolve_left hne⟩

/-- The oriented cross-product $(x(u)\,y(v) - x(v)\,y(u)) \in \mathbb{Z}/p\mathbb{Z}$ of
$x, y : V \to_0 \mathbb{Z}/p\mathbb{Z}$ at $(u, v)$, oriented via `WellOrderingRel`. -/
noncomputable def orientedCross (x y : V →₀ ZMod p) (u v : V) : ZMod p := by
  classical exact
    if WellOrderingRel u v then x u * y v - x v * y u
    else if WellOrderingRel v u then x v * y u - x u * y v
    else 0

/-- Definitional unfolding lemma for `SimpleGraph.orientedCross`. -/
lemma orientedCross_def (x y : V →₀ ZMod p) (u v : V) :
    orientedCross x y u v =
      @ite _ (WellOrderingRel u v) (Classical.propDecidable _) (x u * y v - x v * y u)
        (@ite _ (WellOrderingRel v u) (Classical.propDecidable _) (x v * y u - x u * y v) 0) := rfl

/-- When $u \prec v$ under `WellOrderingRel`, `orientedCross` evaluates to
$x(u)\,y(v) - x(v)\,y(u)$. -/
@[simp]
lemma orientedCross_of_wellOrderingRel (x y : V →₀ ZMod p) {u v : V} (h : WellOrderingRel u v) :
    orientedCross x y u v = x u * y v - x v * y u := by
  classical simp [orientedCross_def, h]

/-- When $v \prec u$ under `WellOrderingRel`, `orientedCross` at $(u, v)$ evaluates to
$x(v)\,y(u) - x(u)\,y(v)$. -/
@[simp]
lemma orientedCross_of_wellOrderingRel_swap (x y : V →₀ ZMod p) {u v : V}
    (h : WellOrderingRel v u) :
    orientedCross x y u v = x v * y u - x u * y v := by
  classical simp [orientedCross_def, h, asymm h]

/-- `SimpleGraph.orientedCross` vanishes on diagonal vertex pairs $(u, u)$. -/
@[simp]
lemma orientedCross_same (x y : V →₀ ZMod p) (u : V) : orientedCross x y u u = 0 := by
  classical simp [orientedCross_def, irrefl u]

/-- `SimpleGraph.orientedCross` is symmetric in its two vertex arguments $(u, v)$. -/
lemma orientedCross_swap (x y : V →₀ ZMod p) (u v : V) :
    orientedCross x y u v = orientedCross x y v u := by
  classical
  rw [orientedCross_def, orientedCross_def]
  split_ifs with h1 h2
  · exact False.elim (asymm h1 h2)
  · rfl
  · rfl
  · rfl

/-- `SimpleGraph.orientedCross` is additive in its first function argument. -/
lemma orientedCross_add_left (x₁ x₂ y : V →₀ ZMod p) (u v : V) :
    orientedCross (x₁ + x₂) y u v = orientedCross x₁ y u v + orientedCross x₂ y u v := by
  classical simp only [orientedCross_def, Finsupp.add_apply]; split_ifs <;> ring

/-- `SimpleGraph.orientedCross` is additive in its second function argument. -/
lemma orientedCross_add_right (x y₁ y₂ : V →₀ ZMod p) (u v : V) :
    orientedCross x (y₁ + y₂) u v = orientedCross x y₁ u v + orientedCross x y₂ u v := by
  classical simp only [orientedCross_def, Finsupp.add_apply]; split_ifs <;> ring

/-- `SimpleGraph.orientedCross` is $(\mathbb{Z}/p\mathbb{Z})$-linear in its first argument. -/
lemma orientedCross_smul_left (c : ZMod p) (x y : V →₀ ZMod p) (u v : V) :
    orientedCross (c • x) y u v = c * orientedCross x y u v := by
  classical simp only [orientedCross_def, Finsupp.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- `SimpleGraph.orientedCross` is $(\mathbb{Z}/p\mathbb{Z})$-linear in its second argument. -/
lemma orientedCross_smul_right (c : ZMod p) (x y : V →₀ ZMod p) (u v : V) :
    orientedCross x (c • y) u v = c * orientedCross x y u v := by
  classical simp only [orientedCross_def, Finsupp.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- `SimpleGraph.orientedCross` vanishes when its first function argument is zero. -/
@[simp]
lemma orientedCross_zero_left (y : V →₀ ZMod p) (u v : V) : orientedCross 0 y u v = 0 := by
  simpa using orientedCross_smul_left 0 0 y u v

/-- `SimpleGraph.orientedCross` vanishes when its second function argument is zero. -/
@[simp]
lemma orientedCross_zero_right (x : V →₀ ZMod p) (u v : V) : orientedCross x 0 u v = 0 := by
  simpa using orientedCross_smul_right 0 x 0 u v

/-- `SimpleGraph.orientedCross` negates when its first function argument is negated. -/
@[simp]
lemma orientedCross_neg_left (x y : V →₀ ZMod p) (u v : V) :
    orientedCross (-x) y u v = -orientedCross x y u v := by
  simpa using orientedCross_smul_left (-1) x y u v

/-- `SimpleGraph.orientedCross` negates when its second function argument is negated. -/
@[simp]
lemma orientedCross_neg_right (x y : V →₀ ZMod p) (u v : V) :
    orientedCross x (-y) u v = -orientedCross x y u v := by
  simpa using orientedCross_smul_right (-1) x y u v

/-- `SimpleGraph.orientedCross` is alternating in its function arguments. -/
@[simp]
lemma orientedCross_self (x : V →₀ ZMod p) (u v : V) : orientedCross x x u v = 0 := by
  classical rw [orientedCross_def]; split_ifs <;> ring

/-- `SimpleGraph.orientedCross` is skew-symmetric in its function arguments. -/
lemma orientedCross_flip (x y : V →₀ ZMod p) (u v : V) :
    orientedCross y x u v = -orientedCross x y u v := by
  classical rw [orientedCross_def, orientedCross_def]; split_ifs <;> ring

/-- For distinct vertices $u \ne v$, `orientedCross` at $(u, v)$ vanishes iff
$x(u)\,y(v) = x(v)\,y(u)$. -/
lemma orientedCross_eq_zero_iff (x y : V →₀ ZMod p) {u v : V} (huv : u ≠ v) :
    orientedCross x y u v = 0 ↔ x u * y v = x v * y u := by
  by_cases h1 : WellOrderingRel u v
  · simp [h1, sub_eq_zero]
  · rw [orientedCross_of_wellOrderingRel_swap x y ((wellOrderingRel_swap_iff huv).mpr h1),
      sub_eq_zero, eq_comm]

/-- For any simple graph $\Gamma$ and $x, y : V \to_0 \mathbb{Z}/p\mathbb{Z}$, the set of
unordered non-edge pairs on which `SimpleGraph.orientedCross` is nonzero is finite. -/
lemma finite_support_orientedCross (Γ : SimpleGraph V) (x y : V →₀ ZMod p) :
    {e : NonEdgePair Γ | Sym2.lift ⟨orientedCross x y, orientedCross_swap x y⟩ e.1 ≠ 0}.Finite := by
  classical
  let S : Finset (Sym2 V) :=
    (x.support ×ˢ y.support).image (fun uv : V × V ↦ s(uv.1, uv.2))
  have hsub : {e : NonEdgePair Γ | Sym2.lift ⟨orientedCross x y, orientedCross_swap x y⟩ e.1 ≠ 0} ⊆
      Subtype.val ⁻¹' (S : Set (Sym2 V)) := by
    rintro ⟨⟨u, v⟩, _⟩ h
    simp only [Set.mem_ofPred_eq, Sym2.lift_mk] at h
    simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_image, Finset.mem_product,
      Finsupp.mem_support_iff, S]
    by_contra hnot
    push Not at hnot
    have hmul {a b : V} (hs : s(a, b) = s(u, v)) : x a * y b = 0 := by
      by_cases hxa : x a = 0
      · simp [hxa]
      · exact mul_eq_zero_of_right _ (by_contra fun hyb ↦ hnot (a, b) ⟨hxa, hyb⟩ hs)
    rcases trichotomous_of WellOrderingRel u v with hlt | rfl | hgt
    · exact h (by simp [hlt, hmul rfl, hmul Sym2.eq_swap])
    · exact h (orientedCross_same x y u)
    · exact h (by simp [hgt, hmul rfl, hmul Sym2.eq_swap])
  exact (S.finite_toSet.preimage Subtype.val_injective.injOn).subset hsub

/-- The alternating bilinear non-edge cocycle
$\omega_\Gamma : (V \to_0 \mathbb{Z}/p\mathbb{Z}) \times (V \to_0 \mathbb{Z}/p\mathbb{Z}) \to
(\mathrm{NonEdgePair}(\Gamma) \to_0 \mathbb{Z}/p\mathbb{Z})$. -/
noncomputable def nonEdgeCocycle (Γ : SimpleGraph V) (x y : V →₀ ZMod p) :
    NonEdgePair Γ →₀ ZMod p :=
  Finsupp.onFinset (finite_support_orientedCross Γ x y).toFinset
    (fun e ↦ Sym2.lift ⟨orientedCross x y, orientedCross_swap x y⟩ e.1)
    (fun _ he ↦ (Set.Finite.mem_toFinset _).mpr he)

/-- Definitional unfolding lemma for `SimpleGraph.nonEdgeCocycle`. -/
lemma nonEdgeCocycle_def (Γ : SimpleGraph V) (x y : V →₀ ZMod p) :
    nonEdgeCocycle Γ x y =
      Finsupp.onFinset (finite_support_orientedCross Γ x y).toFinset
        (fun e ↦ Sym2.lift ⟨orientedCross x y, orientedCross_swap x y⟩ e.1)
        (fun _ he ↦ (Set.Finite.mem_toFinset _).mpr he) := rfl

/-- Pointwise evaluation of `SimpleGraph.nonEdgeCocycle` on a non-edge pair $\{u, v\}$. -/
@[simp]
lemma nonEdgeCocycle_apply (Γ : SimpleGraph V) (x y : V →₀ ZMod p) (u v : V)
    (h : ¬ (s(u, v) : Sym2 V).IsDiag ∧ s(u, v) ∉ Γ.edgeSet) :
    nonEdgeCocycle Γ x y ⟨s(u, v), h⟩ = orientedCross x y u v :=
  congrArg (fun f : NonEdgePair Γ →₀ ZMod p ↦ f ⟨s(u, v), h⟩) (nonEdgeCocycle_def Γ x y)

/-- Pointwise evaluation of `SimpleGraph.nonEdgeCocycle` on `SimpleGraph.mkNonEdgePair`. -/
@[simp]
lemma nonEdgeCocycle_mkNonEdgePair (Γ : SimpleGraph V) (x y : V →₀ ZMod p)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ Γ.Adj u v) :
    nonEdgeCocycle Γ x y (mkNonEdgePair huv hnadj) = orientedCross x y u v :=
  nonEdgeCocycle_apply Γ x y u v (mkNonEdgePair huv hnadj).2

/-- The non-edge cocycle $\omega_\Gamma$ is additive in its first argument. -/
lemma nonEdgeCocycle_add_left (Γ : SimpleGraph V) (x₁ x₂ y : V →₀ ZMod p) :
    nonEdgeCocycle Γ (x₁ + x₂) y = nonEdgeCocycle Γ x₁ y + nonEdgeCocycle Γ x₂ y := by
  ext ⟨⟨u, v⟩, _⟩; simp [orientedCross_add_left]

/-- The non-edge cocycle $\omega_\Gamma$ is additive in its second argument. -/
lemma nonEdgeCocycle_add_right (Γ : SimpleGraph V) (x y₁ y₂ : V →₀ ZMod p) :
    nonEdgeCocycle Γ x (y₁ + y₂) = nonEdgeCocycle Γ x y₁ + nonEdgeCocycle Γ x y₂ := by
  ext ⟨⟨u, v⟩, _⟩; simp [orientedCross_add_right]

/-- The non-edge cocycle $\omega_\Gamma$ is $(\mathbb{Z}/p\mathbb{Z})$-linear in its first
argument. -/
lemma nonEdgeCocycle_smul_left (Γ : SimpleGraph V) (c : ZMod p) (x y : V →₀ ZMod p) :
    nonEdgeCocycle Γ (c • x) y = c • nonEdgeCocycle Γ x y := by
  ext ⟨⟨u, v⟩, _⟩; simp [orientedCross_smul_left]

/-- The non-edge cocycle $\omega_\Gamma$ is $(\mathbb{Z}/p\mathbb{Z})$-linear in its second
argument. -/
lemma nonEdgeCocycle_smul_right (Γ : SimpleGraph V) (c : ZMod p) (x y : V →₀ ZMod p) :
    nonEdgeCocycle Γ x (c • y) = c • nonEdgeCocycle Γ x y := by
  ext ⟨⟨u, v⟩, _⟩; simp [orientedCross_smul_right]

/-- The non-edge cocycle $\omega_\Gamma$ bundled as a $(\mathbb{Z}/p\mathbb{Z})$-bilinear
map into $\mathrm{NonEdgePair}(\Gamma) \to_0 \mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def nonEdgeCocycleBilin (Γ : SimpleGraph V) :
    (V →₀ ZMod p) →ₗ[ZMod p] (V →₀ ZMod p) →ₗ[ZMod p] (NonEdgePair Γ →₀ ZMod p) where
  toFun x :=
    { toFun := fun y ↦ nonEdgeCocycle Γ x y
      map_add' := fun y₁ y₂ ↦ nonEdgeCocycle_add_right Γ x y₁ y₂
      map_smul' := fun c y ↦ nonEdgeCocycle_smul_right Γ c x y }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ nonEdgeCocycle_add_left Γ x₁ x₂ y
  map_smul' c x := LinearMap.ext fun y ↦ nonEdgeCocycle_smul_left Γ c x y

/-- Definitional unfolding lemma for `SimpleGraph.nonEdgeCocycleBilin`. -/
lemma nonEdgeCocycleBilin_def (Γ : SimpleGraph V) :
    (nonEdgeCocycleBilin Γ :
        (V →₀ ZMod p) →ₗ[ZMod p] (V →₀ ZMod p) →ₗ[ZMod p] (NonEdgePair Γ →₀ ZMod p)) =
      { toFun := fun x ↦
          { toFun := fun y ↦ nonEdgeCocycle Γ x y
            map_add' := fun y₁ y₂ ↦ nonEdgeCocycle_add_right Γ x y₁ y₂
            map_smul' := fun c y ↦ nonEdgeCocycle_smul_right Γ c x y }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ nonEdgeCocycle_add_left Γ x₁ x₂ y
        map_smul' := fun c x ↦ LinearMap.ext fun y ↦ nonEdgeCocycle_smul_left Γ c x y } := rfl

/-- Applying `SimpleGraph.nonEdgeCocycleBilin` evaluates `SimpleGraph.nonEdgeCocycle`. -/
@[simp]
lemma nonEdgeCocycleBilin_apply (Γ : SimpleGraph V) (x y : V →₀ ZMod p) :
    nonEdgeCocycleBilin Γ x y = nonEdgeCocycle Γ x y := rfl

/-- `SimpleGraph.nonEdgeCocycle` vanishes when its first argument is zero. -/
@[simp]
lemma nonEdgeCocycle_zero_left (Γ : SimpleGraph V) (y : V →₀ ZMod p) :
    nonEdgeCocycle Γ 0 y = 0 :=
  DFunLike.congr_fun (nonEdgeCocycleBilin Γ).map_zero y

/-- `SimpleGraph.nonEdgeCocycle` vanishes when its second argument is zero. -/
@[simp]
lemma nonEdgeCocycle_zero_right (Γ : SimpleGraph V) (x : V →₀ ZMod p) :
    nonEdgeCocycle Γ x 0 = 0 :=
  (nonEdgeCocycleBilin Γ x).map_zero

/-- `SimpleGraph.nonEdgeCocycle` negates when its first argument is negated. -/
@[simp]
lemma nonEdgeCocycle_neg_left (Γ : SimpleGraph V) (x y : V →₀ ZMod p) :
    nonEdgeCocycle Γ (-x) y = -nonEdgeCocycle Γ x y := by
  ext ⟨⟨u, v⟩, _⟩; simp

/-- `SimpleGraph.nonEdgeCocycle` negates when its second argument is negated. -/
@[simp]
lemma nonEdgeCocycle_neg_right (Γ : SimpleGraph V) (x y : V →₀ ZMod p) :
    nonEdgeCocycle Γ x (-y) = -nonEdgeCocycle Γ x y := by
  ext ⟨⟨u, v⟩, _⟩; simp

/-- The non-edge cocycle $\omega_\Gamma$ is alternating: $\omega_\Gamma(x, x) = 0$. -/
@[simp]
lemma nonEdgeCocycle_self (Γ : SimpleGraph V) (x : V →₀ ZMod p) : nonEdgeCocycle Γ x x = 0 := by
  ext ⟨⟨u, v⟩, _⟩; simp

/-- The non-edge cocycle $\omega_\Gamma$ is skew-symmetric:
$\omega_\Gamma(y, x) = -\omega_\Gamma(x, y)$. -/
lemma nonEdgeCocycle_swap (Γ : SimpleGraph V) (x y : V →₀ ZMod p) :
    nonEdgeCocycle Γ y x = -nonEdgeCocycle Γ x y := by
  ext ⟨⟨u, v⟩, _⟩
  simp only [Finsupp.neg_apply, nonEdgeCocycle_apply]
  exact orientedCross_flip x y u v

/-- The non-edge cocycle $\omega_\Gamma(x, y)$ vanishes iff $x(u)\,y(v) = x(v)\,y(u)$ for every
pair of distinct non-adjacent vertices $u \ne v$ in $\Gamma$. -/
lemma nonEdgeCocycle_eq_zero_iff (Γ : SimpleGraph V) (x y : V →₀ ZMod p) :
    nonEdgeCocycle Γ x y = 0 ↔ ∀ ⦃u v : V⦄, u ≠ v → ¬ Γ.Adj u v → x u * y v = x v * y u := by
  constructor
  · intro h u v huv hnadj
    have heval : nonEdgeCocycle Γ x y (mkNonEdgePair huv hnadj) = 0 := by simp [h]
    exact (orientedCross_eq_zero_iff x y huv).mp heval
  · intro h
    ext ⟨e, hdiag, hnedge⟩
    induction e using Sym2.ind with | _ u v =>
    simp only [Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet] at hdiag hnedge
    simp only [nonEdgeCocycle_apply, Finsupp.zero_apply]
    exact (orientedCross_eq_zero_iff x y hdiag).mpr (h hdiag hnedge)

end SimpleGraph

end NonEdgeCocycle

section MeklerGroupDefs

namespace SimpleGraph

/-- **Mekler's group** $H_p(\Gamma)$ associated to a simple graph $\Gamma = (V, E)$ and modulus $p$,
consisting of an abelianization coordinate $\mathrm{ab} \in (V \to_0 \mathbb{Z}/p\mathbb{Z})$ and a
central coordinate $\mathrm{central}$ in $\mathrm{NonEdgePair}(\Gamma) \to_0 \mathbb{Z}/p\mathbb{Z}$
equipped with the Baer–Lazard multiplication. -/
@[ext]
structure MeklerGroup (p : ℕ) {V : Type*} (Γ : SimpleGraph V) where
  /-- The abelianization coordinate in $V \to_0 \mathbb{Z}/p\mathbb{Z}$. -/
  ab : V →₀ ZMod p
  /-- The central non-edge commutator coordinate in
  $\mathrm{NonEdgePair}(\Gamma) \to_0 \mathbb{Z}/p\mathbb{Z}$. -/
  central : NonEdgePair Γ →₀ ZMod p

namespace MeklerGroup

variable {V : Type*} {p : ℕ} {Γ : SimpleGraph V}

/-- Canonical equivalence between `SimpleGraph.MeklerGroup` and its underlying product of finitely
supported function spaces. -/
def equivProd : MeklerGroup p Γ ≃ (V →₀ ZMod p) × (NonEdgePair Γ →₀ ZMod p) where
  toFun g := (g.ab, g.central)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.equivProd`. -/
lemma equivProd_def :
    (equivProd : MeklerGroup p Γ ≃ (V →₀ ZMod p) × (NonEdgePair Γ →₀ ZMod p)) =
      { toFun := fun g ↦ (g.ab, g.central)
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

/-- Applying `SimpleGraph.MeklerGroup.equivProd` extracts `(g.ab, g.central)`. -/
@[simp]
lemma equivProd_apply (g : MeklerGroup p Γ) : equivProd g = (g.ab, g.central) := rfl

/-- Applying `SimpleGraph.MeklerGroup.equivProd.symm` constructs a Mekler group element from its
coordinate pair. -/
@[simp]
lemma equivProd_symm_apply (x : (V →₀ ZMod p) × (NonEdgePair Γ →₀ ZMod p)) :
    equivProd.symm x = ⟨x.1, x.2⟩ := rfl

/-- For nonzero modulus $p$ and finite vertex type $V$, $H_p(\Gamma)$ is finite. -/
instance instFinite [NeZero p] [Finite V] : Finite (MeklerGroup p Γ) := by
  have : Finite (V →₀ ZMod p) := Finite.of_equiv _ Finsupp.equivFunOnFinite.symm
  have : Finite (NonEdgePair Γ →₀ ZMod p) := Finite.of_equiv _ Finsupp.equivFunOnFinite.symm
  exact Finite.of_equiv _ equivProd.symm

/-- The identity element $(0, 0)$ of `SimpleGraph.MeklerGroup`. -/
noncomputable instance instOne : One (MeklerGroup p Γ) where one := ⟨0, 0⟩

/-- Componentwise negation as the group inverse on `SimpleGraph.MeklerGroup`. -/
noncomputable instance instInv : Inv (MeklerGroup p Γ) where inv g := ⟨-g.ab, -g.central⟩

/-- The Baer–Lazard group multiplication on `SimpleGraph.MeklerGroup`, using `Ring.inverse` so that
the halving factor $(2 : \mathbb{Z}/p\mathbb{Z})^{-1}$ equals the multiplicative inverse of $2$ when
$\gcd(2, p) = 1$ and $0$ when $\gcd(2, p) \ne 1$. -/
noncomputable instance instMul : Mul (MeklerGroup p Γ) where
  mul g h :=
    ⟨g.ab + h.ab, g.central + h.central + Ring.inverse (2 : ZMod p) • nonEdgeCocycle Γ g.ab h.ab⟩

/-- The abelianization coordinate of $1 \in H_p(\Gamma)$ is zero. -/
@[simp] lemma one_ab : (1 : MeklerGroup p Γ).ab = 0 := rfl

/-- The central coordinate of $1 \in H_p(\Gamma)$ is zero. -/
@[simp] lemma one_central : (1 : MeklerGroup p Γ).central = 0 := rfl

/-- The abelianization coordinate of $g^{-1} \in H_p(\Gamma)$ is $-g.\mathrm{ab}$. -/
@[simp] lemma inv_ab (g : MeklerGroup p Γ) : g⁻¹.ab = -g.ab := rfl

/-- The central coordinate of $g^{-1} \in H_p(\Gamma)$ is $-g.\mathrm{central}$. -/
@[simp] lemma inv_central (g : MeklerGroup p Γ) : g⁻¹.central = -g.central := rfl

/-- The abelianization coordinate of $g h \in H_p(\Gamma)$ is $g.\mathrm{ab} + h.\mathrm{ab}$. -/
@[simp] lemma mul_ab (g h : MeklerGroup p Γ) : (g * h).ab = g.ab + h.ab := rfl

/-- The central coordinate of $g h \in H_p(\Gamma)$ is given by the Baer–Lazard cocycle formula. -/
@[simp]
lemma mul_central (g h : MeklerGroup p Γ) :
    (g * h).central =
      g.central + h.central + Ring.inverse (2 : ZMod p) • nonEdgeCocycle Γ g.ab h.ab := rfl

/-- `SimpleGraph.MeklerGroup` is a group under the Baer–Lazard multiplication. -/
noncomputable instance instGroup : Group (MeklerGroup p Γ) where
  mul_assoc g h k := by
    refine MeklerGroup.ext (add_assoc _ _ _) ?_
    simp only [mul_central, mul_ab, nonEdgeCocycle_add_left, nonEdgeCocycle_add_right, smul_add]
    abel
  one_mul g := MeklerGroup.ext (zero_add _) (by simp [nonEdgeCocycle_zero_left])
  mul_one g := MeklerGroup.ext (add_zero _) (by simp [nonEdgeCocycle_zero_right])
  inv_mul_cancel g := MeklerGroup.ext (neg_add_cancel _) (by simp [nonEdgeCocycle_neg_left])

/-- When $\gcd(2, p) \ne 1$, the totalized Baer–Lazard factor `Ring.inverse (2 : ZMod p)` vanishes,
so the central coordinate of $g_1 g_2 \in H_p(\Gamma)$ equals
$g_1.\mathrm{central} + g_2.\mathrm{central}$. -/
lemma mul_central_of_not_coprime (h : ¬ Nat.Coprime 2 p) (g₁ g₂ : MeklerGroup p Γ) :
    (g₁ * g₂).central = g₁.central + g₂.central := by
  have h2 : Ring.inverse (2 : ZMod p) = 0 :=
    Ring.inverse_non_unit _ (by rwa [← Nat.cast_two, ZMod.isUnit_iff_coprime])
  rw [mul_central, h2, zero_smul, add_zero]

/-- When $\gcd(2, p) \ne 1$ (for instance $p = 0$ or $p = 2$), multiplication in $H_p(\Gamma)$ is
commutative, making $H_p(\Gamma)$ the direct-product abelian group. -/
theorem mul_comm_of_not_coprime (h : ¬ Nat.Coprime 2 p) (g₁ g₂ : MeklerGroup p Γ) :
    g₁ * g₂ = g₂ * g₁ :=
  MeklerGroup.ext (add_comm _ _)
    ((mul_central_of_not_coprime h g₁ g₂).trans
      ((add_comm _ _).trans (mul_central_of_not_coprime h g₂ g₁).symm))

/-- In `SimpleGraph.MeklerGroup`, $g^n = (n \cdot g.\mathrm{ab}, n \cdot g.\mathrm{central})$
because $\omega_\Gamma(x, x) = 0$. -/
lemma npow_eq (g : MeklerGroup p Γ) (n : ℕ) :
    g ^ n = ⟨(n : ZMod p) • g.ab, (n : ZMod p) • g.central⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, ih]; ext <;> simp [add_mul, nonEdgeCocycle_smul_left]

/-- The abelianization coordinate of $g^n \in H_p(\Gamma)$ is $(n : \mathbb{Z}/p\mathbb{Z}) \cdot
g.\mathrm{ab}$. -/
@[simp]
lemma npow_ab (g : MeklerGroup p Γ) (n : ℕ) : (g ^ n).ab = (n : ZMod p) • g.ab := by rw [npow_eq]

/-- The central coordinate of $g^n \in H_p(\Gamma)$ is $(n : \mathbb{Z}/p\mathbb{Z}) \cdot
g.\mathrm{central}$. -/
@[simp]
lemma npow_central (g : MeklerGroup p Γ) (n : ℕ) : (g ^ n).central = (n : ZMod p) • g.central := by
  rw [npow_eq]

/-- In `SimpleGraph.MeklerGroup`, $g^n = (n \cdot g.\mathrm{ab}, n \cdot g.\mathrm{central})$ for
every integer $n \in \mathbb{Z}$. -/
lemma zpow_eq (g : MeklerGroup p Γ) (n : ℤ) :
    g ^ n = ⟨(n : ZMod p) • g.ab, (n : ZMod p) • g.central⟩ := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, npow_eq]
  | negSucc n =>
    rw [zpow_negSucc, npow_eq]
    ext <;> simp only [inv_ab, inv_central, Int.cast_negSucc, neg_smul]

/-- The abelianization coordinate of $g^n \in H_p(\Gamma)$ ($n \in \mathbb{Z}$) is
$(n : \mathbb{Z}/p\mathbb{Z}) \cdot g.\mathrm{ab}$. -/
@[simp]
lemma zpow_ab (g : MeklerGroup p Γ) (n : ℤ) : (g ^ n).ab = (n : ZMod p) • g.ab := by rw [zpow_eq]

/-- The central coordinate of $g^n \in H_p(\Gamma)$ ($n \in \mathbb{Z}$) is
$(n : \mathbb{Z}/p\mathbb{Z}) \cdot g.\mathrm{central}$. -/
@[simp]
lemma zpow_central (g : MeklerGroup p Γ) (n : ℤ) :
    (g ^ n).central = (n : ZMod p) • g.central := by
  rw [zpow_eq]

/-- Every element of `SimpleGraph.MeklerGroup` satisfies $g^p = 1$. -/
@[simp]
theorem pow_p (g : MeklerGroup p Γ) : g ^ p = 1 := by rw [npow_eq]; ext <;> simp

variable (p Γ) in
/-- Every Mekler group $H_p(\Gamma)$ is a $p$-group (`IsPGroup p`). -/
theorem isPGroup : IsPGroup p (MeklerGroup p Γ) := fun g ↦ ⟨1, by rw [pow_one, pow_p]⟩

variable (p Γ) in
/-- The group exponent of $H_p(\Gamma)$ divides $p$. -/
theorem exponent_dvd : Monoid.exponent (MeklerGroup p Γ) ∣ p :=
  Monoid.exponent_dvd_of_forall_pow_eq_one pow_p

variable (p Γ) in
/-- For prime $p$ and nonempty vertex type $V$, the group exponent of $H_p(\Gamma)$ equals $p$. -/
theorem exponent_eq [Fact p.Prime] [Nonempty V] : Monoid.exponent (MeklerGroup p Γ) = p := by
  rcases (Nat.dvd_prime Fact.out).mp (exponent_dvd p Γ) with h1 | hp
  · obtain ⟨v⟩ := ‹Nonempty V›
    have hne : (⟨Finsupp.single v 1, 0⟩ : MeklerGroup p Γ) ≠ 1 := fun h ↦
      (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrArg (fun g ↦ g.ab v) h)
    have hsub : Subsingleton (MeklerGroup p Γ) := Monoid.exp_eq_one_iff.mp h1
    exact False.elim (hne (Subsingleton.elim _ _))
  · exact hp

/-- The abelianization projection of a list product in $H_p(\Gamma)$ equals the sum of the
abelianization projections of its factors. -/
lemma prod_ab {l : List (MeklerGroup p Γ)} : l.prod.ab = (l.map MeklerGroup.ab).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- The abelianization projection of $\prod_{i < d} y_i^{c_i}$ in $H_p(\Gamma)$ equals the linear
combination $\sum_{i < d} (c_i : \mathbb{Z}/p\mathbb{Z}) \cdot \mathrm{ab}(y_i)$. -/
lemma prod_ofFn_pow_ab {d : ℕ} (y : Fin d → MeklerGroup p Γ) (c : Fin d → ℕ) :
    ((List.ofFn fun i : Fin d ↦ y i ^ c i).prod).ab =
      ∑ i : Fin d, (c i : ZMod p) • (y i).ab := by
  rw [prod_ab, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Function.comp, npow_ab]

variable (p Γ) in
/-- The canonical vertex generator $x_v = (\mathrm{single}(v, 1), 0) \in H_p(\Gamma)$. -/
noncomputable def gen (v : V) : MeklerGroup p Γ := ⟨Finsupp.single v 1, 0⟩

variable (p Γ) in
/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.gen`. -/
lemma gen_def (v : V) : gen p Γ v = ⟨Finsupp.single v 1, 0⟩ := rfl

/-- The abelianization coordinate of the vertex generator $x_v$ is $\mathrm{single}(v, 1)$. -/
@[simp] lemma gen_ab (v : V) : (gen p Γ v).ab = Finsupp.single v 1 := rfl

/-- The central coordinate of the vertex generator $x_v$ is zero. -/
@[simp] lemma gen_central (v : V) : (gen p Γ v).central = 0 := rfl

/-- The generator $x_v \in H_p(\Gamma)$ equals $1$ iff $1 = 0$ in $\mathbb{Z}/p\mathbb{Z}$. -/
@[simp]
lemma gen_eq_one_iff (v : V) : gen p Γ v = 1 ↔ (1 : ZMod p) = 0 := by
  refine ⟨fun h ↦ by simpa using congrArg (fun g ↦ g.ab v) h, fun h ↦ ?_⟩
  ext <;> simp [h]

/-- The $n$-th power of $x_v \in H_p(\Gamma)$ equals $(\mathrm{single}(v, n), 0)$. -/
@[simp]
lemma gen_pow (v : V) (n : ℕ) : (gen p Γ v) ^ n = ⟨Finsupp.single v (n : ZMod p), 0⟩ := by
  rw [npow_eq]; ext u
  · simp [Finsupp.smul_single]
  · simp

/-- For $n \in \mathbb{Z}$, the $n$-th integer power of $x_v \in H_p(\Gamma)$ equals
$(\mathrm{single}(v, n), 0)$. -/
@[simp]
lemma gen_zpow (v : V) (n : ℤ) : (gen p Γ v) ^ n = ⟨Finsupp.single v (n : ZMod p), 0⟩ := by
  rw [zpow_eq]; ext u
  · simp [Finsupp.smul_single]
  · simp

variable (p Γ) in
/-- The central commutator generator $c_e = (0, \mathrm{single}(e, 1)) \in H_p(\Gamma)$. -/
noncomputable def commGen (e : NonEdgePair Γ) : MeklerGroup p Γ := ⟨0, Finsupp.single e 1⟩

variable (p Γ) in
/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.commGen`. -/
lemma commGen_def (e : NonEdgePair Γ) : commGen p Γ e = ⟨0, Finsupp.single e 1⟩ := rfl

/-- The abelianization coordinate of the commutator generator $c_e$ is zero. -/
@[simp] lemma commGen_ab (e : NonEdgePair Γ) : (commGen p Γ e).ab = 0 := rfl

/-- The central coordinate of the commutator generator $c_e$ is $\mathrm{single}(e, 1)$. -/
@[simp]
lemma commGen_central (e : NonEdgePair Γ) : (commGen p Γ e).central = Finsupp.single e 1 := rfl

variable (p Γ) in
/-- The canonical abelianization homomorphism
$\pi_{\mathrm{ab}} : H_p(\Gamma) \to \mathrm{Multiplicative}(V \to_0 \mathbb{Z}/p\mathbb{Z})$. -/
def abelianizationHom : MeklerGroup p Γ →* Multiplicative (V →₀ ZMod p) where
  toFun g := Multiplicative.ofAdd g.ab
  map_one' := rfl
  map_mul' _ _ := rfl

variable (p Γ) in
/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.abelianizationHom`. -/
lemma abelianizationHom_def (g : MeklerGroup p Γ) :
    abelianizationHom p Γ g = Multiplicative.ofAdd g.ab := rfl

/-- Additive image of `SimpleGraph.MeklerGroup.abelianizationHom` at $g$ is $g.\mathrm{ab}$. -/
@[simp]
lemma toAdd_abelianizationHom (g : MeklerGroup p Γ) :
    Multiplicative.toAdd (abelianizationHom p Γ g) = g.ab := rfl

/-- An element $g \in H_p(\Gamma)$ lies in $\ker(\pi_{\mathrm{ab}})$ iff $g.\mathrm{ab} = 0$. -/
lemma mem_ker_abelianizationHom_iff {g : MeklerGroup p Γ} :
    g ∈ (abelianizationHom p Γ).ker ↔ g.ab = 0 :=
  Multiplicative.ofAdd.injective.eq_iff

variable (p Γ) in
/-- The canonical central inclusion homomorphism
$\iota_Z : \mathrm{Multiplicative}(\mathrm{NonEdgePair}(\Gamma) \to_0 \mathbb{Z}/p\mathbb{Z}) \to
H_p(\Gamma)$ sending $z \mapsto (0, z)$. -/
noncomputable def centerInclusionHom :
    Multiplicative (NonEdgePair Γ →₀ ZMod p) →* MeklerGroup p Γ where
  toFun z := ⟨0, Multiplicative.toAdd z⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

variable (p Γ) in
/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.centerInclusionHom`. -/
lemma centerInclusionHom_def (z : Multiplicative (NonEdgePair Γ →₀ ZMod p)) :
    centerInclusionHom p Γ z = ⟨0, Multiplicative.toAdd z⟩ := rfl

/-- The abelianization coordinate of `SimpleGraph.MeklerGroup.centerInclusionHom` is zero. -/
@[simp]
lemma centerInclusionHom_ab (z : Multiplicative (NonEdgePair Γ →₀ ZMod p)) :
    (centerInclusionHom p Γ z).ab = 0 := rfl

/-- The central coordinate of `SimpleGraph.MeklerGroup.centerInclusionHom` at $z$ is
$\mathrm{toAdd}(z)$. -/
@[simp]
lemma centerInclusionHom_central (z : Multiplicative (NonEdgePair Γ →₀ ZMod p)) :
    (centerInclusionHom p Γ z).central = Multiplicative.toAdd z := rfl

/-- The **support** $\mathrm{supp}(g) \subseteq V$ of $g \in H_p(\Gamma)$ is the support of
$g.\mathrm{ab}$. -/
def support (g : MeklerGroup p Γ) : Finset V := g.ab.support

/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.support`. -/
lemma support_def (g : MeklerGroup p Γ) : g.support = g.ab.support := rfl

/-- The support of an explicit pair $(x, z) \in H_p(\Gamma)$ is the support of $x$. -/
@[simp]
lemma support_mk (x : V →₀ ZMod p) (z : NonEdgePair Γ →₀ ZMod p) :
    (⟨x, z⟩ : MeklerGroup p Γ).support = x.support := rfl

/-- A vertex $v \in V$ belongs to $g.\mathrm{support}$ iff $g.\mathrm{ab}(v) \ne 0$. -/
@[simp, grind =]
lemma mem_support_iff {g : MeklerGroup p Γ} {v : V} : v ∈ g.support ↔ g.ab v ≠ 0 :=
  Finsupp.mem_support_iff

/-- The support of $1 \in H_p(\Gamma)$ is empty. -/
@[simp] lemma support_one : (1 : MeklerGroup p Γ).support = ∅ := Finsupp.support_zero

/-- Taking the group inverse preserves `SimpleGraph.MeklerGroup.support`. -/
@[simp]
lemma support_inv (g : MeklerGroup p Γ) : g⁻¹.support = g.support := Finsupp.support_neg g.ab

/-- The support of $g \in H_p(\Gamma)$ is empty if and only if $g.\mathrm{ab} = 0$. -/
@[simp, grind =]
lemma support_eq_empty_iff {g : MeklerGroup p Γ} : g.support = ∅ ↔ g.ab = 0 :=
  Finsupp.support_eq_empty

/-- Every central commutator generator $c_e \in H_p(\Gamma)$ has empty support. -/
@[simp]
lemma support_commGen (e : NonEdgePair Γ) : (commGen p Γ e).support = ∅ := Finsupp.support_zero

/-- Every element in the image of `SimpleGraph.MeklerGroup.centerInclusionHom` has empty
support. -/
@[simp]
lemma support_centerInclusionHom (z : Multiplicative (NonEdgePair Γ →₀ ZMod p)) :
    (centerInclusionHom p Γ z).support = ∅ := Finsupp.support_zero

/-- Multiplying on the right by an element with zero abelianization coordinate preserves support. -/
lemma support_mul_of_ab_eq_zero_right (g : MeklerGroup p Γ) {z : MeklerGroup p Γ}
    (hz : z.ab = 0) : (g * z).support = g.support := by ext u; simp [hz]

/-- Multiplying on the left by an element with zero abelianization coordinate preserves support. -/
lemma support_mul_of_ab_eq_zero_left {z : MeklerGroup p Γ} (hz : z.ab = 0)
    (g : MeklerGroup p Γ) : (z * g).support = g.support := by ext u; simp [hz]

/-- Whenever $1 \ne 0$ in $\mathbb{Z}/p\mathbb{Z}$, the support of $x_v \in H_p(\Gamma)$ is
$\{v\}$. -/
lemma support_gen (h1 : (1 : ZMod p) ≠ 0) (v : V) : (gen p Γ v).support = {v} := by
  classical simp [support_def, Finsupp.support_single, h1]

/-- Whenever $(n : \mathbb{Z}/p\mathbb{Z}) \ne 0$, the support of $x_v^n \in H_p(\Gamma)$ is
$\{v\}$. -/
lemma support_gen_pow {v : V} {n : ℕ} (hn : (n : ZMod p) ≠ 0) :
    ((gen p Γ v) ^ n).support = {v} := by
  classical simp [Finsupp.support_single, hn]

/-- The **support length** $\ell(g) = |\mathrm{supp}(g)|$ of $g \in H_p(\Gamma)$. -/
def supportLength (g : MeklerGroup p Γ) : ℕ := g.support.card

/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.supportLength`. -/
lemma supportLength_def (g : MeklerGroup p Γ) : g.supportLength = g.support.card := rfl

/-- The support length of an explicit pair $(x, z) \in H_p(\Gamma)$ is $|\mathrm{supp}(x)|$. -/
@[simp]
lemma supportLength_mk (x : V →₀ ZMod p) (z : NonEdgePair Γ →₀ ZMod p) :
    (⟨x, z⟩ : MeklerGroup p Γ).supportLength = x.support.card := rfl

/-- The support length of $g \in H_p(\Gamma)$ is zero if and only if $g.\mathrm{ab} = 0$. -/
@[simp, grind =]
lemma supportLength_eq_zero_iff {g : MeklerGroup p Γ} : g.supportLength = 0 ↔ g.ab = 0 := by
  rw [supportLength_def, Finset.card_eq_zero, support_eq_empty_iff]

/-- The support length of $1 \in H_p(\Gamma)$ is zero. -/
@[simp]
lemma supportLength_one : (1 : MeklerGroup p Γ).supportLength = 0 :=
  supportLength_eq_zero_iff.mpr one_ab

/-- Taking the group inverse preserves `SimpleGraph.MeklerGroup.supportLength`. -/
@[simp]
lemma supportLength_inv (g : MeklerGroup p Γ) : g⁻¹.supportLength = g.supportLength := by
  rw [supportLength_def, support_inv, ← supportLength_def]

/-- Every central commutator generator $c_e \in H_p(\Gamma)$ has support length zero. -/
@[simp]
lemma supportLength_commGen (e : NonEdgePair Γ) : (commGen p Γ e).supportLength = 0 :=
  supportLength_eq_zero_iff.mpr (commGen_ab e)

/-- Every element in the image of `centerInclusionHom` has support length zero. -/
@[simp]
lemma supportLength_centerInclusionHom (z : Multiplicative (NonEdgePair Γ →₀ ZMod p)) :
    (centerInclusionHom p Γ z).supportLength = 0 :=
  supportLength_eq_zero_iff.mpr (centerInclusionHom_ab z)

/-- Whenever $1 \ne 0$ in $\mathbb{Z}/p\mathbb{Z}$, the support length of $x_v \in H_p(\Gamma)$ is
$1$. -/
lemma supportLength_gen (h1 : (1 : ZMod p) ≠ 0) (v : V) : (gen p Γ v).supportLength = 1 := by
  rw [supportLength_def, support_gen h1, Finset.card_singleton]

/-- An element $g \in H_p(\Gamma)$ has support length $1$ iff its support is a singleton $\{v\}$. -/
lemma supportLength_eq_one_iff {g : MeklerGroup p Γ} :
    g.supportLength = 1 ↔ ∃ v : V, g.support = {v} :=
  Finset.card_eq_one

/-- An element $g \in H_p(\Gamma)$ has support length $> 1$ iff its support contains two distinct
vertices. -/
lemma one_lt_supportLength_iff {g : MeklerGroup p Γ} :
    1 < g.supportLength ↔ ∃ u v : V, u ∈ g.support ∧ v ∈ g.support ∧ u ≠ v :=
  Finset.one_lt_card_iff

/-- An element $g \in H_p(\Gamma)$ is **vertex-like** if $g = x_v^m z$ for some vertex $v \in V$,
natural exponent $m \in \mathbb{N}$ with $(m : \mathbb{Z}/p\mathbb{Z}) \ne 0$, and central element
$z \in Z(H_p(\Gamma))$. -/
def IsVertexLike (g : MeklerGroup p Γ) : Prop :=
  ∃ (v : V) (m : ℕ) (z : MeklerGroup p Γ),
    (m : ZMod p) ≠ 0 ∧ z ∈ Subgroup.center (MeklerGroup p Γ) ∧ g = (gen p Γ v) ^ m * z

/-- Definitional equality for `SimpleGraph.MeklerGroup.IsVertexLike`. -/
lemma isVertexLike_def (g : MeklerGroup p Γ) :
    g.IsVertexLike =
      (∃ (v : V) (m : ℕ) (z : MeklerGroup p Γ),
        (m : ZMod p) ≠ 0 ∧ z ∈ Subgroup.center (MeklerGroup p Γ) ∧ g = (gen p Γ v) ^ m * z) := rfl

/-- Unfolding characterization of `SimpleGraph.MeklerGroup.IsVertexLike`. -/
@[simp, grind =]
lemma isVertexLike_iff {g : MeklerGroup p Γ} :
    g.IsVertexLike ↔
      ∃ (v : V) (m : ℕ) (z : MeklerGroup p Γ),
        (m : ZMod p) ≠ 0 ∧ z ∈ Subgroup.center (MeklerGroup p Γ) ∧ g = (gen p Γ v) ^ m * z :=
  Iff.rfl

/-- For nonzero modulus $p$, an element $g \in H_p(\Gamma)$ is vertex-like if and only if
$g = x_v^r z$ for some vertex $v \in V$, canonical residue $0 < r < p$, and central element
$z \in Z(H_p(\Gamma))$. -/
theorem isVertexLike_iff_exists_lt [NeZero p] {g : MeklerGroup p Γ} :
    g.IsVertexLike ↔
      ∃ (v : V) (r : ℕ) (z : MeklerGroup p Γ),
        0 < r ∧ r < p ∧ z ∈ Subgroup.center (MeklerGroup p Γ) ∧ g = (gen p Γ v) ^ r * z := by
  constructor
  · rintro ⟨v, m, z, hm, hz, rfl⟩
    refine ⟨v, m % p, z, ?_, Nat.mod_lt m (NeZero.pos p), hz, ?_⟩
    · exact Nat.pos_of_ne_zero fun hmod ↦
        hm ((ZMod.natCast_eq_zero_iff m p).mpr (Nat.dvd_of_mod_eq_zero hmod))
    · have hpow : (gen p Γ v) ^ m = (gen p Γ v) ^ (m % p) := by
        rw [gen_pow, gen_pow, ZMod.natCast_mod]
      rw [hpow]
  · rintro ⟨v, r, z, hr_pos, hr_lt, hz, rfl⟩
    refine ⟨v, r, z, fun hr0 ↦ ?_, hz, rfl⟩
    exact absurd (Nat.le_of_dvd hr_pos ((ZMod.natCast_eq_zero_iff r p).mp hr0)) hr_lt.not_ge

/-- For any prime $p$ and nonempty vertex type $V$, $H_p(\Gamma)$ is nontrivial. -/
instance instNontrivial [Fact p.Prime] [Nonempty V] : Nontrivial (MeklerGroup p Γ) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨⟨gen p Γ v, 1, by simp⟩⟩

/-- Every canonical vertex generator $x_v \in H_p(\Gamma)$ over a prime $p$ is vertex-like. -/
theorem gen_isVertexLike [Fact p.Prime] (v : V) : (gen p Γ v).IsVertexLike :=
  ⟨v, 1, 1, by simp, Subgroup.one_mem _, by simp⟩

private lemma ringInverse_two_add_ringInverse_two [Fact p.Prime] (hp : p ≠ 2) :
    Ring.inverse (2 : ZMod p) + Ring.inverse (2 : ZMod p) = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [Ne, ← Nat.cast_two, ZMod.natCast_eq_zero_iff, Nat.dvd_prime Nat.prime_two]
    exact not_or.mpr ⟨(Fact.out : p.Prime).ne_one, hp⟩
  rw [Ring.inverse_eq_inv, ← two_mul, mul_inv_cancel₀ h2]

/-- For an odd prime $p$, if every vertex of $\Gamma$ has at least one distinct non-neighbor, then
every central element $g \in Z(H_p(\Gamma))$ has $g.\mathrm{ab} = 0$. -/
theorem ab_eq_zero_of_mem_center [Fact p.Prime] (hp : p ≠ 2)
    (hΓ : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) {g : MeklerGroup p Γ}
    (hg : g ∈ Subgroup.center (MeklerGroup p Γ)) : g.ab = 0 := by
  ext u
  obtain ⟨w, hwu, hnadj⟩ := hΓ u
  have hcent := congrArg MeklerGroup.central ((Subgroup.mem_center_iff.mp hg (gen p Γ w)).symm)
  simp only [mul_central, gen_ab, gen_central, add_zero, zero_add] at hcent
  rw [nonEdgeCocycle_swap Γ g.ab (Finsupp.single w 1), smul_neg] at hcent
  have hcoc : nonEdgeCocycle Γ g.ab (Finsupp.single w 1) = 0 := by
    calc
      nonEdgeCocycle Γ g.ab (Finsupp.single w 1)
        = (Ring.inverse (2 : ZMod p) + Ring.inverse (2 : ZMod p)) •
            nonEdgeCocycle Γ g.ab (Finsupp.single w 1) := by
          rw [ringInverse_two_add_ringInverse_two hp, one_smul]
      _ = (g.central + Ring.inverse (2 : ZMod p) • nonEdgeCocycle Γ g.ab (Finsupp.single w 1)) -
            (g.central +
              -(Ring.inverse (2 : ZMod p) • nonEdgeCocycle Γ g.ab (Finsupp.single w 1))) := by
          rw [add_smul]; abel
      _ = 0 := by rw [hcent, sub_self]
  have heq := (nonEdgeCocycle_eq_zero_iff Γ g.ab (Finsupp.single w 1)).mp hcoc hwu.symm hnadj
  classical
  simpa [hwu.symm] using heq

/-- If $p$ is an odd prime and every vertex of $\Gamma$ has a distinct non-neighbor, no element
$g \in H_p(\Gamma)$ with $g.\mathrm{ab} = 0$ is vertex-like. -/
theorem not_isVertexLike_of_ab_eq_zero [Fact p.Prime] (hp : p ≠ 2)
    (hΓ : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) {g : MeklerGroup p Γ}
    (hg : g.ab = 0) : ¬ g.IsVertexLike := by
  rintro ⟨v, m, z, hm, hz, rfl⟩
  have hzab : z.ab = 0 := ab_eq_zero_of_mem_center hp hΓ hz
  have hab_v : ((gen p Γ v) ^ m * z).ab v = 0 := by rw [hg, Finsupp.zero_apply]
  simp only [mul_ab, gen_pow, Finsupp.single_eq_same, hzab, add_zero] at hab_v
  exact hm hab_v

/-- Concrete non-vacuity witness: in $H_3(C_5)$ over `SimpleGraph.cycleGraph 5`, there exists a
vertex-like element. -/
theorem cycleGraph_five_exists_isVertexLike :
    ∃ g : MeklerGroup 3 (SimpleGraph.cycleGraph 5), g.IsVertexLike := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨gen 3 (SimpleGraph.cycleGraph 5) 0, gen_isVertexLike 0⟩

/-- Concrete non-tautology witness: in $H_3(C_5)$ over `SimpleGraph.cycleGraph 5`, there exists an
element that is not vertex-like. -/
theorem cycleGraph_five_exists_not_isVertexLike :
    ∃ g : MeklerGroup 3 (SimpleGraph.cycleGraph 5), ¬ g.IsVertexLike := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hC5 : ∀ u : Fin 5, ∃ w : Fin 5, w ≠ u ∧ ¬ (SimpleGraph.cycleGraph 5).Adj u w := by decide
  exact ⟨1, not_isVertexLike_of_ab_eq_zero (by decide) hC5 rfl⟩

/-- Non-vacuity witness: there exists a nontrivial Mekler group over a nontrivial vertex type and
prime modulus containing a vertex-like element. -/
theorem exists_isVertexLike :
    ∃ (V : Type) (p : ℕ) (Γ : SimpleGraph V) (g : MeklerGroup p Γ),
      Nontrivial V ∧ p.Prime ∧ Nontrivial (MeklerGroup p Γ) ∧ g.IsVertexLike := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := cycleGraph_five_exists_isVertexLike
  exact ⟨Fin 5, 3, SimpleGraph.cycleGraph 5, g,
    inferInstance, Nat.prime_three, inferInstance, hg⟩

/-- Non-tautology witness: there exists a nontrivial Mekler group over a nontrivial vertex type and
prime modulus containing an element that is not vertex-like. -/
theorem exists_not_isVertexLike :
    ∃ (V : Type) (p : ℕ) (Γ : SimpleGraph V) (g : MeklerGroup p Γ),
      Nontrivial V ∧ p.Prime ∧ Nontrivial (MeklerGroup p Γ) ∧ ¬ g.IsVertexLike := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := cycleGraph_five_exists_not_isVertexLike
  exact ⟨Fin 5, 3, SimpleGraph.cycleGraph 5, g,
    inferInstance, Nat.prime_three, inferInstance, hg⟩

end MeklerGroup

end SimpleGraph

end MeklerGroupDefs
