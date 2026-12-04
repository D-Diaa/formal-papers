module

public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import PaperLib.GroupTheory.BassSerre.Axis
public import PaperLib.GroupTheory.Ends.NestedCut
public import PaperLib.GroupTheory.GeometricGroupTheory.SchreierGraph
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.FreeGroup.Basic

import PaperLib.GroupTheory.BassSerre.MinimalSubtree
import PaperLib.GroupTheory.Ends.BarycentricDunwoody
import PaperLib.GroupTheory.Index.HyperbolicEnds
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Multi-Ended Groups, Proper Cuts, and Embedded Free Subgroups

This module proves that every group $G$ with at least three ends ($3 \le e(G, \{1\})$) is finitely
generated, admits a proper $S$-almost-invariant cut for every finite symmetric generating set
$S \subseteq G$, and contains an embedded non-abelian free subgroup $F_2 \hookrightarrow G$. The
proof combines Dunwoody's barycentric structure tree with a finite-edge-stabilizer dichotomy for
hyperbolic axes and a tree ping-pong argument on nearest-point projections.

## Main definitions

This module introduces no new definitions; all results are stated on the canonical carriers
`Group.pairEndCount`, `Group.IsFiniteSymmGenSet`, `Group.IsProperAlmostInvariant`, `TauCeti.GTree`,
`TauCeti.GTree.IsHyperbolic`, `TauCeti.GTree.minSet`, and `FreeGroup (Fin 2)`.

## Main results

* `PaperLib.GroupTheory.Geometric.exists_isProperAlmostInvariant_of_two_le_pairEndCount`: a group
  with $2 \le e(G, \{1\})$ is finitely generated and admits a proper $S$-almost-invariant cut for
  every finite symmetric generating set $S$.
* `PaperLib.GroupTheory.Geometric.finiteIndex_zpowers_of_smul_minSet_eq` and
  `PaperLib.GroupTheory.Geometric.pairEndCount_eq_two_of_smul_minSet_eq`: if $G$ acts without
  inversions on a Serre tree with finite dart stabilizers and preserves the axis of a hyperbolic
  element $a \in G$, then $\langle a \rangle$ has finite index in $G$ and $e(G, \{1\}) = 2$.
* `PaperLib.GroupTheory.Geometric.finite_minSet_inter_of_ne`: in a $G$-tree with finite dart
  stabilizers, distinct axes of hyperbolic elements with equal translation length have finite
  intersection.
* `PaperLib.GroupTheory.Geometric.exists_freeGroupFinTwo_injective_of_finite_minSet_inter`:
  hyperbolic elements in a $G$-tree whose axes have finite intersection admit positive powers
  generating an embedded free subgroup $F_2 \hookrightarrow G$.
* `PaperLib.GroupTheory.Geometric.exists_properCut_and_freeGroupFinTwo_of_three_le_pairEndCount`:
  every group with $3 \le e(G, \{1\})$ is finitely generated, admits a proper almost-invariant cut
  for every finite symmetric generating set, and admits an injective homomorphism
  $F_2 \hookrightarrow G$.

## References

* M. J. Dunwoody, *Cutting up graphs*, Combinatorica **2** (1982), 15–23.
* J.-P. Serre, *Trees*, Springer Monographs in Mathematics, Springer-Verlag, Berlin, 1980.
* J. R. Stallings, *On torsion-free groups with infinitely many ends*, Ann. of Math. (2) **88**
  (1968), 312–334.
-/

public section

namespace PaperLib.GroupTheory.Geometric

open TauCeti
open scoped Pointwise

universe u v w

/-! ### Part 1: Proper Almost-Invariant Cuts from Multi-Endedness -/

/-- A group with at least two ends is finitely generated and admits a proper almost-invariant cut
with respect to every finite symmetric generating set. -/
theorem exists_isProperAlmostInvariant_of_two_le_pairEndCount
    {G : Type u} [Group G] (hend : 2 ≤ Group.pairEndCount G ⊥) :
    Group.FG G ∧
      ∀ {S : Set G}, Group.IsFiniteSymmGenSet S →
        ∃ A : Set G, Group.IsProperAlmostInvariant S A := by
  have hfg : Group.FG G := by
    by_contra hnot
    have h0 := Group.pairEndCount_eq_zero_of_not_fg (⊥ : Subgroup G) hnot
    rw [h0] at hend
    exact absurd hend (by decide)
  refine ⟨hfg, fun {S} hS ↦ ?_⟩
  rcases hS with ⟨hS_fin, _, _, hS_gen⟩
  have hend_eq : (SimpleGraph.mulCayley S).endCount = Group.pairEndCount G ⊥ := by
    rw [Group.pairEndCount_eq_endCount_cosetSchreier (⊥ : Subgroup G) hS_fin hS_gen]
    exact (SimpleGraph.Iso.endCount_eq
      ((SimpleGraph.cosetSchreierBotIsoRightCayley S).trans
        (SimpleGraph.rightCayleyInvIso S))).symm
  have hnot_le_one : ¬ (SimpleGraph.mulCayley S).endCount ≤ 1 := by
    rw [hend_eq]
    intro hle
    exact absurd (le_trans hend hle) (by decide)
  rw [SimpleGraph.endCount_le_iff] at hnot_le_one
  push Not at hnot_le_one
  obtain ⟨K, hK⟩ := hnot_le_one
  have hnt :
      Nontrivial
        {C : (SimpleGraph.mulCayley S).ComponentCompl (K : Set G) // (C : Set G).Infinite} :=
    (ENat.one_lt_card_iff_nontrivial _).mp hK
  obtain ⟨⟨C₁, hC₁_inf⟩, ⟨C₂, hC₂_inf⟩, hne⟩ := hnt
  have hCne : C₁ ≠ C₂ := fun h ↦ hne (Subtype.ext h)
  refine ⟨(C₁ : Set G), (Group.isProperAlmostInvariant_iff S (C₁ : Set G)).mpr ⟨?_, ?_⟩⟩
  · rw [Group.isAlmostInvariant_iff]
    let f : G × G → G × G := fun p ↦ (p.1 * p.2⁻¹, p.2)
    have hsub : Group.cutBoundary S (C₁ : Set G) ⊆
        ((K : Set G) ×ˢ S) ∪ (f '' ((K : Set G) ×ˢ S)) := by
      rintro ⟨g, s⟩ hmem
      rw [Group.mem_cutBoundary_iff] at hmem
      rcases hmem with ⟨hs, ⟨hg, hgs⟩ | ⟨hg, hgs⟩⟩
      · have hne_g : g ≠ g * s := fun h ↦ hgs (h ▸ hg)
        have hadj : (SimpleGraph.mulCayley S).Adj g (g * s) :=
          (SimpleGraph.mulCayley_adj S g (g * s)).mpr ⟨hne_g, Or.inl (by simpa using hs)⟩
        have hgsK : g * s ∈ (K : Set G) := by
          by_contra hnotK
          exact hgs (C₁.mem_of_adj g (g * s) hg hnotK hadj)
        exact Or.inr ⟨(g * s, s), ⟨hgsK, hs⟩, by simp [f]⟩
      · have hne_g : g * s ≠ g := fun h ↦ hg (h ▸ hgs)
        have hadj : (SimpleGraph.mulCayley S).Adj (g * s) g :=
          (SimpleGraph.mulCayley_adj S (g * s) g).mpr ⟨hne_g, Or.inr (by simpa using hs)⟩
        have hgK : g ∈ (K : Set G) := by
          by_contra hnotK
          exact hg (C₁.mem_of_adj (g * s) g hgs hnotK hadj)
        exact Or.inl ⟨hgK, hs⟩
    have hKS_fin : ((K : Set G) ×ˢ S).Finite := K.finite_toSet.prod hS_fin
    exact (hKS_fin.union (hKS_fin.image f)).subset hsub
  · rw [Group.isProperCut_iff]
    refine ⟨hC₁_inf, hC₂_inf.mono fun x hx₂ hx₁ ↦ hCne ?_⟩
    obtain ⟨_, hmk₁⟩ := (SimpleGraph.ComponentCompl.mem_supp_iff).mp hx₁
    obtain ⟨_, hmk₂⟩ := (SimpleGraph.ComponentCompl.mem_supp_iff).mp hx₂
    exact hmk₁.symm.trans hmk₂

/-! ### Private Helpers for Trees, Integer Isometries, and Hyperbolic Axes -/

private lemma isHyperbolic_iff_translationLength_pos {G : Type u} [Group G]
    (T : GTree.{v, w} G) {g : G} :
    T.IsHyperbolic g ↔ 0 < T.translationLength g := by
  rw [T.isHyperbolic_iff, Nat.pos_iff_ne_zero, ne_eq, T.translationLength_eq_zero_iff,
    T.isElliptic_iff]
  push Not
  rfl

private lemma isHyperbolic_inv {G : Type u} [Group G] (T : GTree.{v, w} G) {g : G}
    (hg : T.IsHyperbolic g) : T.IsHyperbolic g⁻¹ := by
  rw [isHyperbolic_iff_translationLength_pos, T.translationLength_inv]
  exact (isHyperbolic_iff_translationLength_pos T).mp hg

private lemma isHyperbolic_conj {G : Type u} [Group G] (T : GTree.{v, w} G) {g h : G}
    (hg : T.IsHyperbolic g) : T.IsHyperbolic (h * g * h⁻¹) := by
  rw [isHyperbolic_iff_translationLength_pos, T.translationLength_conj]
  exact (isHyperbolic_iff_translationLength_pos T).mp hg

private lemma mem_of_isConvex_of_dist_eq {Γ : SerreGraph.{v, w}} (hT : Γ.IsTree)
    {C : Set Γ.V} (hC : Γ.IsConvex C) {a b x : Γ.V} (ha : a ∈ C) (hb : b ∈ C)
    (hdist : Γ.dist a b = Γ.dist a x + Γ.dist x b) : x ∈ C := by
  set p := hT.proj hC ⟨a, ha⟩ x
  have hp_mem : p ∈ C := hT.proj_mem hC ⟨a, ha⟩ x
  have hxa : Γ.dist x a = Γ.dist x p + Γ.dist p a := hT.dist_eq_add_dist_proj hC ⟨a, ha⟩ x a ha
  have hxb : Γ.dist x b = Γ.dist x p + Γ.dist p b := hT.dist_eq_add_dist_proj hC ⟨a, ha⟩ x b hb
  have htri : Γ.dist a b ≤ Γ.dist a p + Γ.dist p b :=
    Γ.dist_triangle ⟨hT.reducedPath a p⟩ ⟨hT.reducedPath p b⟩
  have hzero : Γ.dist x p = 0 := by
    have hcomm1 : Γ.dist a x = Γ.dist x a := Γ.dist_comm a x
    have hcomm2 : Γ.dist a p = Γ.dist p a := Γ.dist_comm a p
    omega
  have hxp : x = p := (Γ.dist_eq_zero_iff ⟨hT.reducedPath x p⟩).mp hzero
  exact hxp ▸ hp_mem

private lemma existsUnique_dart_of_dist_eq_one {Γ : SerreGraph.{v, w}} (hT : Γ.IsTree)
    {u v : Γ.V} (hdist : Γ.dist u v = 1) :
    ∃! e : Γ.E, Γ.src e = u ∧ Γ.tgt e = v := by
  have hlen : (hT.reducedPath u v).length = 1 := by
    rw [hT.length_reducedPath_eq_dist, hdist]
  have hex : ∃ e : Γ.E, Γ.src e = u ∧ Γ.tgt e = v := by
    cases hp : hT.reducedPath u v with
    | nil =>
      rw [hp] at hlen
      simp at hlen
    | cons p e =>
      cases p with
      | nil => exact ⟨e.1, e.2.1, e.2.2⟩
      | cons _ _ =>
        rw [hp] at hlen
        simp only [Quiver.Path.length] at hlen
        omega
  obtain ⟨e₀, hsrc₀, htgt₀⟩ := hex
  refine ⟨e₀, ⟨hsrc₀, htgt₀⟩, fun e ⟨hsrc, htgt⟩ ↦ ?_⟩
  let d₀ : u ⟶ v := ⟨e₀, hsrc₀, htgt₀⟩
  let d : u ⟶ v := ⟨e, hsrc, htgt⟩
  have hp₀ : d₀.toPath = hT.reducedPath u v :=
    hT.eq_reducedPath_of_isReduced (SerreGraph.Path.isReduced_toPath Γ d₀)
  have hp : d.toPath = hT.reducedPath u v :=
    hT.eq_reducedPath_of_isReduced (SerreGraph.Path.isReduced_toPath Γ d)
  have hdarts := congrArg (SerreGraph.Path.darts Γ) (hp.trans hp₀.symm)
  simp only [Quiver.Hom.toPath, SerreGraph.Path.darts_cons, SerreGraph.Path.darts_nil,
    List.nil_append, List.cons.injEq, and_true] at hdarts
  exact hdarts

private lemma int_isometry_affine {f : ℤ → ℤ}
    (hf : ∀ m n : ℤ, (f m - f n).natAbs = (m - n).natAbs) :
    (f 1 - f 0 = 1 ∨ f 1 - f 0 = -1) ∧ ∀ m : ℤ, f m = (f 1 - f 0) * m + f 0 := by
  have h01 : (f 1 - f 0).natAbs = 1 := by simpa using hf 1 0
  have hε : f 1 - f 0 = 1 ∨ f 1 - f 0 = -1 := by omega
  refine ⟨hε, fun m ↦ ?_⟩
  have hm0 : (f m - f 0).natAbs = m.natAbs := by simpa using hf m 0
  have hm1 : (f m - f 1).natAbs = (m - 1).natAbs := hf m 1
  rcases hε with h1 | h1 <;> rw [h1] <;> omega

private lemma nat_isometry_affine {f : ℕ → ℤ}
    (hf : ∀ m n : ℕ, (f m - f n).natAbs = ((m : ℤ) - (n : ℤ)).natAbs) :
    (f 1 - f 0 = 1 ∨ f 1 - f 0 = -1) ∧ ∀ n : ℕ, f n = f 0 + (f 1 - f 0) * (n : ℤ) := by
  have h01 : (f 1 - f 0).natAbs = 1 := by simpa using hf 1 0
  have hε : f 1 - f 0 = 1 ∨ f 1 - f 0 = -1 := by omega
  refine ⟨hε, fun n ↦ ?_⟩
  have hn0 : (f n - f 0).natAbs = n := by simpa using hf n 0
  have hn1 : (f n - f 1).natAbs = ((n : ℤ) - 1).natAbs := by simpa using hf n 1
  rcases hε with h1 | h1 <;> rw [h1] <;> omega

private lemma zpow_smul_projMinSet {G : Type u} [Group G] (T : GTree.{v, w} G)
    (a : G) (k : ℤ) (v : T.V) :
    a ^ k • T.projMinSet a v = T.projMinSet a (a ^ k • v) := by
  have hinv_all : ∀ x : T.V, a⁻¹ • T.projMinSet a x = T.projMinSet a (a⁻¹ • x) := fun x ↦ by
    have h := congrArg (fun y : T.V ↦ a⁻¹ • y) (T.g_smul_projMinSet a (a⁻¹ • x))
    simpa [inv_smul_smul, smul_inv_smul] using h.symm
  induction k generalizing v with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, mul_smul, mul_smul, T.g_smul_projMinSet, ih]
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, mul_smul, hinv_all, ih]

/-! ### Part 2: Line-Axis Stabilizer and Finite-Intersection Dichotomy -/

/-- If a group `G` acts without inversions on a Serre tree with finite dart stabilizers and
globally preserves the axis of a hyperbolic element `a`, then `Subgroup.zpowers a` has finite
index in `G`. -/
theorem finiteIndex_zpowers_of_smul_minSet_eq
    {G : Type u} [Group G] (T : GTree.{v, w} G)
    [∀ e : T.E, Finite (MulAction.stabilizer G e)]
    {a : G} (ha : T.IsHyperbolic a)
    (hinv : ∀ g : G, g • T.minSet a = T.minSet a) :
    (Subgroup.zpowers a).FiniteIndex := by
  let α := ha.axisEquiv
  let d : ℕ := T.translationLength a
  have hd_pos : 0 < d := (isHyperbolic_iff_translationLength_pos T).mp ha
  have : NeZero d := ⟨Nat.pos_iff_ne_zero.mp hd_pos⟩
  let φ : G → ℤ → ℤ := fun g m ↦
    α.symm ⟨g • (α m).1, (congrArg (g • (α m).1 ∈ ·) (hinv g)).mp
      (Set.smul_mem_smul_set (α m).2)⟩
  have hφ_apply : ∀ (g : G) (m : ℤ), (α (φ g m)).1 = g • (α m).1 := fun g m ↦ by
    change (α (α.symm ⟨g • (α m).1, _⟩)).1 = g • (α m).1
    simp
  have hφ_mul : ∀ (g₁ g₂ : G) (m : ℤ), φ (g₁ * g₂) m = φ g₁ (φ g₂ m) := fun g₁ g₂ m ↦ by
    apply α.injective
    apply Subtype.ext
    rw [hφ_apply, hφ_apply, hφ_apply, mul_smul]
  have hφ_one : ∀ m : ℤ, φ 1 m = m := fun m ↦ by
    apply α.injective
    apply Subtype.ext
    rw [hφ_apply, one_smul]
  have hφ_zpow : ∀ (k m : ℤ), φ (a ^ k) m = m + k * (d : ℤ) := fun k m ↦ by
    apply α.injective
    apply Subtype.ext
    rw [hφ_apply, ha.zpow_smul_axisEquiv]
  have hφ_iso : ∀ (g : G) (m n : ℤ), (φ g m - φ g n).natAbs = (m - n).natAbs := fun g m n ↦ by
    rw [← ha.dist_axisEquiv (φ g m) (φ g n), hφ_apply, hφ_apply, T.dist_smul, ha.dist_axisEquiv]
  let ε : G → ℤ := fun g ↦ φ g 1 - φ g 0
  let τ : G → ℤ := fun g ↦ φ g 0
  have hε_pm : ∀ g : G, ε g = 1 ∨ ε g = -1 := fun g ↦ (int_isometry_affine (hφ_iso g)).1
  have hφ_lin : ∀ (g : G) (m : ℤ), φ g m = ε g * m + τ g :=
    fun g m ↦ (int_isometry_affine (hφ_iso g)).2 m
  have hφ_inv : ∀ (g : G) (n : ℤ), φ g⁻¹ n = ε g * (n - τ g) := fun g n ↦ by
    have hcomp : φ g (φ g⁻¹ n) = n := by rw [← hφ_mul, mul_inv_cancel, hφ_one]
    rw [hφ_lin] at hcomp
    rcases hε_pm g with h1 | h1 <;> rw [h1] at hcomp ⊢ <;> linarith
  have hdist01 : T.dist (α 0).1 (α 1).1 = 1 := by
    rw [ha.dist_axisEquiv]; decide
  obtain ⟨e₀, ⟨he₀_src, he₀_tgt⟩, he₀_uniq⟩ := existsUnique_dart_of_dist_eq_one T.isTree hdist01
  let π : G → Bool × ZMod d := fun g ↦ (decide (ε g = 1), (τ g : ZMod d))
  have : Finite (Set.range π) := Subtype.finite
  let rep : Set.range π → G := fun p ↦ p.2.choose
  have hrep : ∀ p : Set.range π, π (rep p) = p.1 := fun p ↦ p.2.choose_spec
  let F : Set.range π × MulAction.stabilizer G e₀ → G ⧸ Subgroup.zpowers a :=
    fun q ↦ ((rep q.1 * q.2.1 : G) : G ⧸ Subgroup.zpowers a)
  have hF_surj : Function.Surjective F := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      let p : Set.range π := ⟨π g, ⟨g, rfl⟩⟩
      let g₁ : G := rep p
      have hπ_eq : π g₁ = π g := hrep p
      have hε_eq : ε g₁ = ε g := by
        have h1 : decide (ε g₁ = 1) = decide (ε g = 1) := congrArg Prod.fst hπ_eq
        rcases hε_pm g₁ with hg₁ | hg₁ <;> rcases hε_pm g with hg | hg <;> simp_all
      have hdvd : (d : ℤ) ∣ τ g - τ g₁ :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub (τ g₁) (τ g) d).mp (congrArg Prod.snd hπ_eq)
      obtain ⟨c, hc⟩ := hdvd
      let k : ℤ := ε g₁ * c
      let h : G := g₁⁻¹ * g * a ^ (-k)
      have hφ_h : ∀ m : ℤ, φ h m = m := fun m ↦ by
        rw [hφ_mul, hφ_mul, hφ_inv, hφ_lin, hφ_zpow]
        have hsq : ε g₁ * ε g₁ = 1 := by rcases hε_pm g₁ with h1 | h1 <;> simp [h1]
        have hprod : ε g₁ * ε g = 1 := by rw [← hε_eq, hsq]
        have hlin : ε g₁ * (ε g * (m + -k * (d : ℤ)) + τ g - τ g₁) =
            (ε g₁ * ε g) * (m - k * (d : ℤ)) + ε g₁ * (τ g - τ g₁) := by ring
        rw [hlin, hprod, hc]
        dsimp only [k]
        ring
      have hh_fix0 : h • (α 0).1 = (α 0).1 := by rw [← hφ_apply, hφ_h]
      have hh_fix1 : h • (α 1).1 = (α 1).1 := by rw [← hφ_apply, hφ_h]
      have hh_stab : h ∈ MulAction.stabilizer G e₀ := by
        change h • e₀ = e₀
        exact he₀_uniq (h • e₀) ⟨by rw [T.src_smul, he₀_src, hh_fix0],
          by rw [T.tgt_smul, he₀_tgt, hh_fix1]⟩
      refine ⟨(p, ⟨h, hh_stab⟩), ?_⟩
      change ((g₁ * h : G) : G ⧸ Subgroup.zpowers a) = (g : G ⧸ Subgroup.zpowers a)
      rw [QuotientGroup.eq]
      have heq : (g₁ * h)⁻¹ * g = a ^ k := by dsimp only [h]; group
      rw [heq]
      exact ⟨k, rfl⟩
  have : Finite (G ⧸ Subgroup.zpowers a) := Finite.of_surjective F hF_surj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Under the hypotheses of `finiteIndex_zpowers_of_smul_minSet_eq`, the group `G` has exactly
two ends. -/
theorem pairEndCount_eq_two_of_smul_minSet_eq
    {G : Type u} [Group G] (T : GTree.{v, w} G)
    [∀ e : T.E, Finite (MulAction.stabilizer G e)]
    {a : G} (ha : T.IsHyperbolic a)
    (hinv : ∀ g : G, g • T.minSet a = T.minSet a) :
    Group.pairEndCount G ⊥ = 2 := by
  have : (Subgroup.zpowers a).FiniteIndex :=
    finiteIndex_zpowers_of_smul_minSet_eq T ha hinv
  let ψ : Multiplicative ℤ →* Subgroup.zpowers a :=
    (zpowersHom G a).codRestrict (Subgroup.zpowers a) fun x ↦ ⟨Multiplicative.toAdd x, rfl⟩
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hpow : a ^ (Multiplicative.toAdd x) = 1 := congrArg Subtype.val hx
    have hact := ha.zpow_smul_axisEquiv (Multiplicative.toAdd x) 0
    rw [hpow, one_smul] at hact
    have hidx : 0 = 0 + Multiplicative.toAdd x * (T.translationLength a : ℤ) :=
      ha.axisEquiv.injective (Subtype.ext hact)
    have hd_pos : 0 < T.translationLength a := (isHyperbolic_iff_translationLength_pos T).mp ha
    have hx0 : Multiplicative.toAdd x = 0 := by nlinarith
    exact Multiplicative.toAdd.injective hx0
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨_, k, rfl⟩
    exact ⟨Multiplicative.ofAdd k, rfl⟩
  let e : Multiplicative ℤ ≃* Subgroup.zpowers a := MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  rw [← Group.pairEndCount_subgroup_bot_eq (Subgroup.zpowers a), ← MulEquiv.pairEndCount_bot_eq e,
    Group.pairEndCount_int_bot]

/-- In a `G`-tree with finite dart stabilizers, distinct axes of two hyperbolic elements with equal
translation length have finite intersection. -/
theorem finite_minSet_inter_of_ne
    {G : Type u} [Group G] (T : GTree.{v, w} G)
    [∀ e : T.E, Finite (MulAction.stabilizer G e)]
    {a b : G} (ha : T.IsHyperbolic a) (hb : T.IsHyperbolic b)
    (hlen : T.translationLength b = T.translationLength a)
    (hne : T.minSet b ≠ T.minSet a) :
    (T.minSet a ∩ T.minSet b).Finite := by
  by_contra hinf
  have hinf' : (T.minSet a ∩ T.minSet b).Infinite := hinf
  let α := ha.axisEquiv
  let β := hb.axisEquiv
  let d : ℕ := T.translationLength a
  let I : Set ℤ := {m : ℤ | (α m).1 ∈ T.minSet b}
  have hI_inf : I.Infinite := by
    refine Set.Infinite.of_image (f := fun m : ℤ ↦ (α m).1) ?_
    have himg : (fun m : ℤ ↦ (α m).1) '' I = T.minSet a ∩ T.minSet b := by
      ext v
      constructor
      · rintro ⟨m, hm, rfl⟩
        exact ⟨(α m).2, hm⟩
      · rintro ⟨hva, hvb⟩
        refine ⟨α.symm ⟨v, hva⟩, ?_, by simp⟩
        simpa [I] using hvb
    rwa [himg]
  have hI_conv : ∀ {m₁ m m₂ : ℤ}, m₁ ∈ I → m₂ ∈ I → m₁ ≤ m → m ≤ m₂ → m ∈ I := by
    intro m₁ m m₂ hm₁ hm₂ h1 h2
    refine mem_of_isConvex_of_dist_eq T.isTree (T.isConvex_minSet b) hm₁ hm₂ ?_
    rw [ha.dist_axisEquiv, ha.dist_axisEquiv, ha.dist_axisEquiv]
    omega
  have hray : ∃ (M σ : ℤ), (σ = 1 ∨ σ = -1) ∧ ∀ n : ℕ, M + σ * (n : ℤ) ∈ I := by
    by_cases hup : BddAbove I
    · by_cases hlo : BddBelow I
      · obtain ⟨U, hU⟩ := hup
        obtain ⟨L, hL⟩ := hlo
        have hsub : I ⊆ Set.Icc L U := fun m hm ↦ ⟨hL hm, hU hm⟩
        exact absurd ((Set.finite_Icc L U).subset hsub) hI_inf
      · obtain ⟨M, hM⟩ := hI_inf.nonempty
        refine ⟨M, -1, Or.inr rfl, fun n ↦ ?_⟩
        have hnot : ¬ ∀ x ∈ I, M + (-1) * (n : ℤ) ≤ x := fun h ↦ hlo ⟨M + (-1) * (n : ℤ), h⟩
        push Not at hnot
        obtain ⟨m₁, hm₁, hlt⟩ := hnot
        exact hI_conv hm₁ hM (le_of_lt hlt) (by omega)
    · obtain ⟨M, hM⟩ := hI_inf.nonempty
      refine ⟨M, 1, Or.inl rfl, fun n ↦ ?_⟩
      have hnot : ¬ ∀ x ∈ I, x ≤ M + 1 * (n : ℤ) := fun h ↦ hup ⟨M + 1 * (n : ℤ), h⟩
      push Not at hnot
      obtain ⟨m₂, hm₂, hlt⟩ := hnot
      exact hI_conv hM hm₂ (by omega) (le_of_lt hlt)
  obtain ⟨M, σ, hσ, hM_ray⟩ := hray
  let a' : G := if σ = 1 then a else a⁻¹
  have ha'_hyp : T.IsHyperbolic a' := by
    rcases hσ with rfl | rfl
    · simpa [a'] using ha
    · simpa [a'] using isHyperbolic_inv T ha
  have ha'_min : T.minSet a' = T.minSet a := by
    rcases hσ with rfl | rfl
    · simp [a']
    · simp [a', T.minSet_inv]
  have ha'_step : ∀ n : ℕ, a' • (α (M + σ * (n : ℤ))).1 = (α (M + σ * ((n + d : ℕ) : ℤ))).1 := by
    intro n
    rcases hσ with rfl | rfl
    · simp only [a', ↓reduceIte, one_mul]
      rw [ha.smul_axisEquiv]
      congr 2
      push_cast
      ring
    · have hneq : (-1 : ℤ) ≠ 1 := by decide
      simp only [a', hneq, ↓reduceIte]
      have hact := ha.zpow_smul_axisEquiv (-1) (M + (-1) * (n : ℤ))
      rw [zpow_neg_one] at hact
      rw [hact]
      congr 2
      push_cast
      ring
  have ha'_pow : ∀ k n : ℕ,
      a' ^ k • (α (M + σ * (n : ℤ))).1 = (α (M + σ * ((n + k * d : ℕ) : ℤ))).1 := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      rw [pow_succ', mul_smul, ih, ha'_step]
      congr 2
      push_cast
      ring
  let f : ℕ → ℤ := fun n ↦ β.symm ⟨(α (M + σ * (n : ℤ))).1, hM_ray n⟩
  have hf_apply : ∀ n : ℕ, (β (f n)).1 = (α (M + σ * (n : ℤ))).1 := fun n ↦ by
    change (β (β.symm ⟨(α (M + σ * (n : ℤ))).1, hM_ray n⟩)).1 = _
    simp
  have hf_iso : ∀ n₁ n₂ : ℕ, (f n₁ - f n₂).natAbs = ((n₁ : ℤ) - (n₂ : ℤ)).natAbs := by
    intro n₁ n₂
    rw [← hb.dist_axisEquiv, hf_apply, hf_apply, ha.dist_axisEquiv]
    rcases hσ with rfl | rfl
    · congr 1; ring
    · have harg : M + -1 * (n₁ : ℤ) - (M + -1 * (n₂ : ℤ)) = -((n₁ : ℤ) - (n₂ : ℤ)) := by ring
      rw [harg, Int.natAbs_neg]
  obtain ⟨hη, hf_lin⟩ := nat_isometry_affine hf_iso
  let η : ℤ := f 1 - f 0
  let b' : G := if η = 1 then b else b⁻¹
  have hb'_hyp : T.IsHyperbolic b' := by
    rcases hη with h1 | h1
    · simpa [b', η, h1] using hb
    · have hne1 : η ≠ 1 := by omega
      simpa [b', hne1] using isHyperbolic_inv T hb
  have hb'_min : T.minSet b' = T.minSet b := by
    rcases hη with h1 | h1
    · simp [b', η, h1]
    · have hne1 : η ≠ 1 := by omega
      simp [b', hne1, T.minSet_inv]
  have hb'_step : ∀ n : ℕ, b' • (α (M + σ * (n : ℤ))).1 = (α (M + σ * ((n + d : ℕ) : ℤ))).1 := by
    intro n
    rw [← hf_apply n, ← hf_apply (n + d), hf_lin n, hf_lin (n + d)]
    rcases hη with h1 | h1
    · have hη1 : η = 1 := h1
      simp only [b', hη1, ↓reduceIte]
      rw [hb.smul_axisEquiv, hlen]
      congr 2
      change f 0 + η * (n : ℤ) + (d : ℤ) = f 0 + η * ((n + d : ℕ) : ℤ)
      rw [hη1]
      push_cast
      ring
    · have hη1 : η = -1 := h1
      have hne1 : η ≠ 1 := by omega
      simp only [b', hne1, ↓reduceIte]
      have hact := hb.zpow_smul_axisEquiv (-1) (f 0 + η * (n : ℤ))
      rw [zpow_neg_one, hlen] at hact
      change b⁻¹ • (β (f 0 + η * (n : ℤ))).1 = (β (f 0 + η * ((n + d : ℕ) : ℤ))).1
      rw [hact]
      congr 2
      rw [hη1]
      push_cast
      ring
  let h : G := a'⁻¹ * b'
  have hh_fix : ∀ n : ℕ, h • (α (M + σ * (n : ℤ))).1 = (α (M + σ * (n : ℤ))).1 := fun n ↦ by
    dsimp only [h]
    rw [mul_smul, hb'_step n, ← ha'_step n, inv_smul_smul]
  have hdist01 : T.dist (α (M + σ * (0 : ℕ))).1 (α (M + σ * (1 : ℕ))).1 = 1 := by
    rw [ha.dist_axisEquiv]
    rcases hσ with rfl | rfl <;> simp
  obtain ⟨e₀, ⟨he₀_src, he₀_tgt⟩, _⟩ := existsUnique_dart_of_dist_eq_one T.isTree hdist01
  have hstab : ∀ k : ℕ, (a' ^ k)⁻¹ * h * a' ^ k ∈ MulAction.stabilizer G e₀ := by
    intro k
    have hdist_k : T.dist (T.src (a' ^ k • e₀)) (T.tgt (a' ^ k • e₀)) = 1 := by
      rw [T.src_smul, T.tgt_smul, T.dist_smul, he₀_src, he₀_tgt, hdist01]
    obtain ⟨_, ⟨_, _⟩, hek_uniq⟩ := existsUnique_dart_of_dist_eq_one T.isTree hdist_k
    have hfix_src : h • T.src (a' ^ k • e₀) = T.src (a' ^ k • e₀) := by
      rw [T.src_smul, he₀_src, ha'_pow, hh_fix]
    have hfix_tgt : h • T.tgt (a' ^ k • e₀) = T.tgt (a' ^ k • e₀) := by
      rw [T.tgt_smul, he₀_tgt, ha'_pow, hh_fix]
    have hfix_dart : h • (a' ^ k • e₀) = a' ^ k • e₀ := by
      have h1 := hek_uniq (a' ^ k • e₀) ⟨rfl, rfl⟩
      have h2 := hek_uniq (h • (a' ^ k • e₀))
        ⟨by rw [T.src_smul, hfix_src], by rw [T.tgt_smul, hfix_tgt]⟩
      exact h2.trans h1.symm
    change ((a' ^ k)⁻¹ * h * a' ^ k) • e₀ = e₀
    rw [mul_smul, mul_smul, hfix_dart, inv_smul_smul]
  obtain ⟨k₁, k₂, hkne, hkeq⟩ :=
    Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ ↦ (⟨(a' ^ k)⁻¹ * h * a' ^ k, hstab k⟩ : MulAction.stabilizer G e₀))
  have hkeq' : (a' ^ k₁)⁻¹ * h * a' ^ k₁ = (a' ^ k₂)⁻¹ * h * a' ^ k₂ :=
    congrArg Subtype.val hkeq
  have hcomm_aux : ∀ {m n : ℕ}, m < n →
      (a' ^ m)⁻¹ * h * a' ^ m = (a' ^ n)⁻¹ * h * a' ^ n →
      ∃ r : ℕ, 0 < r ∧ h * a' ^ r * h⁻¹ = a' ^ r := by
    intro m n hlt heq
    refine ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
    have hpow : a' ^ n = a' ^ (n - m) * a' ^ m := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
    have hmul := congrArg (fun x : G ↦ a' ^ n * x * (a' ^ m)⁻¹) heq
    rw [hpow] at hmul
    have hcomm : a' ^ (n - m) * h = h * a' ^ (n - m) := by
      calc a' ^ (n - m) * h
          = a' ^ (n - m) * a' ^ m * ((a' ^ m)⁻¹ * h * a' ^ m) * (a' ^ m)⁻¹ := by group
        _ = a' ^ (n - m) * a' ^ m * ((a' ^ (n - m) * a' ^ m)⁻¹ * h * (a' ^ (n - m) * a' ^ m)) *
              (a' ^ m)⁻¹ := hmul
        _ = h * a' ^ (n - m) := by group
    rw [← hcomm]
    group
  have hcomm_r : ∃ r : ℕ, 0 < r ∧ h * a' ^ r * h⁻¹ = a' ^ r := by
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · exact hcomm_aux hlt hkeq'
    · exact hcomm_aux hgt hkeq'.symm
  obtain ⟨r, hr_pos, hconj⟩ := hcomm_r
  have hh_inv : h • T.minSet a = T.minSet a := by
    have hr_ne : (r : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hr_pos)
    have hmin_r : T.minSet (a' ^ (r : ℤ)) = T.minSet a := by
      rw [ha'_hyp.minSet_zpow hr_ne, ha'_min]
    have hconj' : h * a' ^ (r : ℤ) * h⁻¹ = a' ^ (r : ℤ) := by
      simpa [zpow_natCast] using hconj
    rw [← hmin_r, ← T.minSet_conj, hconj']
  have hb'_inv : b' • T.minSet a = T.minSet a := by
    have hb'_eq : b' = a' * h := by dsimp only [h]; group
    rw [hb'_eq, mul_smul, hh_inv, ← ha'_min, T.smul_minSet_self]
  have hb'_inv_zpow : ∀ (k : ℤ), ∀ v ∈ T.minSet a, b' ^ k • v ∈ T.minSet a := by
    have hb'_inv_neg : b'⁻¹ • T.minSet a = T.minSet a := by
      calc b'⁻¹ • T.minSet a = b'⁻¹ • (b' • T.minSet a) := by rw [hb'_inv]
        _ = T.minSet a := inv_smul_smul b' (T.minSet a)
    intro k
    induction k with
    | zero => intro v hv; simpa using hv
    | succ n ih =>
      intro v hv
      rw [zpow_add_one, mul_smul]
      exact ih (b' • v) (hb'_inv ▸ Set.smul_mem_smul_set hv)
    | pred n ih =>
      intro v hv
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul]
      exact ih (b'⁻¹ • v) (hb'_inv_neg ▸ Set.smul_mem_smul_set hv)
  have hsub : T.minSet b ⊆ T.minSet a := by
    rw [← hb'_min]
    exact hb'_hyp.minSet_subset_of_invariant_convex (T.minSet_nonempty a)
      (T.isConvex_minSet a) hb'_inv_zpow
  let g : ℤ → ℤ := fun k ↦ α.symm ⟨(β k).1, hsub (β k).2⟩
  have hg_apply : ∀ k : ℤ, (α (g k)).1 = (β k).1 := fun k ↦ by
    change (α (α.symm ⟨(β k).1, hsub (β k).2⟩)).1 = (β k).1
    simp
  have hg_iso : ∀ k₁ k₂ : ℤ, (g k₁ - g k₂).natAbs = (k₁ - k₂).natAbs := fun k₁ k₂ ↦ by
    rw [← ha.dist_axisEquiv, hg_apply, hg_apply, hb.dist_axisEquiv]
  obtain ⟨hg_pm, hg_lin⟩ := int_isometry_affine hg_iso
  have hsup : T.minSet a ⊆ T.minSet b := by
    intro v hv
    let n := α.symm ⟨v, hv⟩
    let k := (g 1 - g 0) * (n - g 0)
    have hgk : g k = n := by
      rw [hg_lin k]
      rcases hg_pm with h1 | h1 <;> dsimp only [k] <;> rw [h1] <;> ring
    have heq : (β k).1 = v := by
      rw [← hg_apply k, hgk]
      simp [n]
    exact heq ▸ (β k).2
  exact hne (Set.Subset.antisymm hsub hsup)

/-! ### Part 3: Tree Ping-Pong for Hyperbolic Elements with Bounded Axis Intersection -/

private lemma finite_projMinSet_image {G : Type u} [Group G] (T : GTree.{v, w} G)
    {a b : G} (hfin : (T.minSet a ∩ T.minSet b).Finite) :
    (T.projMinSet a '' T.minSet b).Finite := by
  by_cases hne : (T.minSet a ∩ T.minSet b).Nonempty
  · obtain ⟨z, hza, hzb⟩ := hne
    refine hfin.subset ?_
    rintro _ ⟨y, hyb, rfl⟩
    refine ⟨T.projMinSet_mem a y, ?_⟩
    have hdist : T.dist y z = T.dist y (T.projMinSet a y) + T.dist (T.projMinSet a y) z := by
      rw [T.projMinSet_def]
      exact T.isTree.dist_eq_add_dist_proj (T.isConvex_minSet a) (T.minSet_nonempty a) y z hza
    exact mem_of_isConvex_of_dist_eq T.isTree (T.isConvex_minSet b) hyb hzb hdist
  · have hdisj : Disjoint (T.minSet a) (T.minSet b) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
    obtain ⟨⟨qa, qb⟩, ⟨hqa, hqb, hdist⟩, _⟩ :=
      T.isTree.existsUnique_bridge_pair hdisj (T.isConvex_minSet a) (T.isConvex_minSet b)
        (T.minSet_nonempty a) (T.minSet_nonempty b)
    refine (Set.finite_singleton qa).subset ?_
    rintro _ ⟨y, hyb, rfl⟩
    rw [Set.mem_singleton_iff, T.projMinSet_def]
    exact T.isTree.proj_left_eq_of_bridge hdisj (T.isConvex_minSet a) (T.isConvex_minSet b)
      (T.minSet_nonempty a) (T.minSet_nonempty b) hqa hqb hdist hyb

private lemma isReduced_comp_comp_of_ne_nil {Γ : SerreGraph.{v, w}} {x y z t : Γ.V}
    {p₁ : Γ.Path x y} {p₂ : Γ.Path y z} {p₃ : Γ.Path z t}
    (h₁₂ : SerreGraph.Path.IsReduced Γ (p₁.comp p₂))
    (h₂₃ : SerreGraph.Path.IsReduced Γ (p₂.comp p₃))
    (hne : SerreGraph.Path.darts Γ p₂ ≠ []) :
    SerreGraph.Path.IsReduced Γ ((p₁.comp p₂).comp p₃) := by
  have h₂₃' := (SerreGraph.Path.isReduced_comp_iff Γ p₂ p₃).mp h₂₃
  rw [SerreGraph.Path.isReduced_comp_iff]
  refine ⟨h₁₂, h₂₃'.2.1, fun e he f hf ↦ ?_⟩
  rw [SerreGraph.Path.darts_comp, List.getLast?_append_of_ne_nil _ hne] at he
  exact h₂₃'.2.2 e he f hf

private lemma dist_eq_add_dist_projMinSet_of_proj_ne {G : Type u} [Group G] (T : GTree.{v, w} G)
    (a : G) {v y : T.V} (hne : T.projMinSet a v ≠ T.projMinSet a y) :
    T.dist v y = T.dist v (T.projMinSet a v) + T.dist (T.projMinSet a v) y := by
  set pv := T.projMinSet a v
  set py := T.projMinSet a y
  let p₁ := T.isTree.reducedPath v pv
  let p₂ := T.isTree.reducedPath pv py
  let p₃ := T.isTree.reducedPath py y
  have h₁₂_eq : p₁.comp p₂ = T.isTree.reducedPath v py := by
    dsimp only [p₁, p₂, pv]
    rw [T.projMinSet_def]
    exact T.isTree.reducedPath_proj_comp (T.isConvex_minSet a) (T.minSet_nonempty a) v
      (T.projMinSet_mem a y)
  have h₂₃_eq : p₂.comp p₃ = T.isTree.reducedPath pv y := by
    have hrev :
        ((T.isTree.reducedPath y py).comp (T.isTree.reducedPath py pv)).reverse =
          (T.isTree.reducedPath y pv).reverse := by
      congr 1
      dsimp only [py]
      rw [T.projMinSet_def]
      exact T.isTree.reducedPath_proj_comp (T.isConvex_minSet a) (T.minSet_nonempty a) y
        (T.projMinSet_mem a v)
    rw [Quiver.Path.reverse_comp, T.isTree.reducedPath_reverse, T.isTree.reducedPath_reverse,
      T.isTree.reducedPath_reverse] at hrev
    exact hrev
  have hp₂_ne : SerreGraph.Path.darts T.toSerreGraph p₂ ≠ [] := by
    intro hnil
    have hlen : p₂.length = 0 := by
      rw [← SerreGraph.Path.length_darts T.toSerreGraph p₂, hnil]; rfl
    rw [T.isTree.length_reducedPath_eq_dist] at hlen
    exact hne ((T.toSerreGraph.dist_eq_zero_iff ⟨p₂⟩).mp hlen)
  have hred : SerreGraph.Path.IsReduced T.toSerreGraph ((p₁.comp p₂).comp p₃) :=
    isReduced_comp_comp_of_ne_nil
      (h₁₂_eq ▸ T.isTree.reducedPath_isReduced v py)
      (h₂₃_eq ▸ T.isTree.reducedPath_isReduced pv y) hp₂_ne
  have hfull : (p₁.comp p₂).comp p₃ = T.isTree.reducedPath v y :=
    T.isTree.eq_reducedPath_of_isReduced hred
  have hlen_full := congrArg Quiver.Path.length hfull
  have hlen_23 := congrArg Quiver.Path.length h₂₃_eq
  have hlen_1 : p₁.length = T.dist v pv := T.isTree.length_reducedPath_eq_dist v pv
  simp only [Quiver.Path.length_comp, T.isTree.length_reducedPath_eq_dist] at hlen_full hlen_23
  omega

/-- If two hyperbolic elements in a `G`-tree have axes with finite intersection, then sufficiently
large equal positive powers generate an embedded free subgroup `FreeGroup (Fin 2)`. -/
theorem exists_freeGroupFinTwo_injective_of_finite_minSet_inter
    {G : Type u} [Group G] (T : GTree.{v, w} G)
    {a b : G} (ha : T.IsHyperbolic a) (hb : T.IsHyperbolic b)
    (hfin : (T.minSet a ∩ T.minSet b).Finite) :
    ∃ N : ℕ, 1 ≤ N ∧ Function.Injective (FreeGroup.lift ![a ^ N, b ^ N]) := by
  let α := ha.axisEquiv
  let β := hb.axisEquiv
  let da : ℕ := T.translationLength a
  let db : ℕ := T.translationLength b
  have hda : 1 ≤ da := (isHyperbolic_iff_translationLength_pos T).mp ha
  have hdb : 1 ≤ db := (isHyperbolic_iff_translationLength_pos T).mp hb
  let pa : T.V → ℤ := fun x ↦ α.symm ⟨T.projMinSet a x, T.projMinSet_mem a x⟩
  let pb : T.V → ℤ := fun x ↦ β.symm ⟨T.projMinSet b x, T.projMinSet_mem b x⟩
  have hpa_apply : ∀ x : T.V, (α (pa x)).1 = T.projMinSet a x := fun x ↦ by
    change (α (α.symm ⟨T.projMinSet a x, T.projMinSet_mem a x⟩)).1 = _
    simp
  have hpb_apply : ∀ x : T.V, (β (pb x)).1 = T.projMinSet b x := fun x ↦ by
    change (β (β.symm ⟨T.projMinSet b x, T.projMinSet_mem b x⟩)).1 = _
    simp
  have hpa_zpow : ∀ (k : ℤ) (x : T.V), pa (a ^ k • x) = pa x + k * (da : ℤ) := fun k x ↦ by
    apply α.injective
    apply Subtype.ext
    rw [hpa_apply, ← zpow_smul_projMinSet, ← hpa_apply, ha.zpow_smul_axisEquiv]
  have hpb_zpow : ∀ (k : ℤ) (x : T.V), pb (b ^ k • x) = pb x + k * (db : ℤ) := fun k x ↦ by
    apply β.injective
    apply Subtype.ext
    rw [hpb_apply, ← zpow_smul_projMinSet, ← hpb_apply, hb.zpow_smul_axisEquiv]
  have hpa_proj_idem : ∀ x : T.V, pa (T.projMinSet a x) = pa x := fun x ↦ by
    apply α.injective
    apply Subtype.ext
    rw [hpa_apply, hpa_apply, T.projMinSet_def, T.projMinSet_def, T.isTree.proj_idem]
  have hfin_ab : (T.projMinSet a '' T.minSet b).Finite := finite_projMinSet_image T hfin
  have hfin_ba : (T.projMinSet b '' T.minSet a).Finite :=
    finite_projMinSet_image T (Set.inter_comm (T.minSet a) (T.minSet b) ▸ hfin)
  have hfin_pa : ((fun y ↦ (pa y).natAbs) '' T.minSet b).Finite := by
    have heq : (fun y ↦ (pa y).natAbs) '' T.minSet b =
        (fun x ↦ (pa x).natAbs) '' (T.projMinSet a '' T.minSet b) := by
      ext n
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨T.projMinSet a y, ⟨y, hy, rfl⟩, congrArg Int.natAbs (hpa_proj_idem y)⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, congrArg Int.natAbs (hpa_proj_idem y).symm⟩
    rw [heq]
    exact hfin_ab.image _
  have hpb_proj_idem : ∀ x : T.V, pb (T.projMinSet b x) = pb x := fun x ↦ by
    apply β.injective
    apply Subtype.ext
    rw [hpb_apply, hpb_apply, T.projMinSet_def, T.projMinSet_def, T.isTree.proj_idem]
  have hfin_pb : ((fun x ↦ (pb x).natAbs) '' T.minSet a).Finite := by
    have heq : (fun x ↦ (pb x).natAbs) '' T.minSet a =
        (fun y ↦ (pb y).natAbs) '' (T.projMinSet b '' T.minSet a) := by
      ext n
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨T.projMinSet b x, ⟨x, hx, rfl⟩, congrArg Int.natAbs (hpb_proj_idem x)⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, congrArg Int.natAbs (hpb_proj_idem x).symm⟩
    rw [heq]
    exact hfin_ba.image _
  obtain ⟨M, hM⟩ := (hfin_pa.union hfin_pb).bddAbove
  have hM_pa : ∀ y ∈ T.minSet b, (pa y).natAbs ≤ M := fun y hy ↦
    hM (Or.inl ⟨y, hy, rfl⟩)
  have hM_pb : ∀ x ∈ T.minSet a, (pb x).natAbs ≤ M := fun x hx ↦
    hM (Or.inr ⟨x, hx, rfl⟩)
  have hsep_ab : ∀ x : T.V, M < (pa x).natAbs → (pb x).natAbs ≤ M := by
    intro x hx
    have hgate : ∀ y ∈ T.minSet b,
        T.dist x y = T.dist x (T.projMinSet a x) + T.dist (T.projMinSet a x) y := by
      intro y hy
      refine dist_eq_add_dist_projMinSet_of_proj_ne T a fun heq ↦ ?_
      have hpa_eq : pa x = pa y := by
        apply α.injective
        apply Subtype.ext
        rw [hpa_apply, hpa_apply, heq]
      have hle := hM_pa y hy
      omega
    have hproj_eq : T.projMinSet b (T.projMinSet a x) = T.projMinSet b x := by
      conv_rhs => rw [T.projMinSet_def]
      refine (T.isTree.eq_proj_iff_dist_le (T.isConvex_minSet b) (T.minSet_nonempty b)).mpr
        ⟨T.projMinSet_mem b _, fun y hy ↦ ?_⟩
      rw [hgate _ (T.projMinSet_mem b _), hgate y hy]
      have hmin : T.dist (T.projMinSet a x) (T.projMinSet b (T.projMinSet a x)) ≤
          T.dist (T.projMinSet a x) y := by
        have h := (T.isTree.eq_proj_iff_dist_le (T.isConvex_minSet b) (T.minSet_nonempty b)
          (x := T.projMinSet a x)).mp rfl
        rw [T.projMinSet_def b (T.projMinSet a x)]
        exact h.2 y hy
      omega
    have hpb_eq : pb x = pb (T.projMinSet a x) := by
      apply β.injective
      apply Subtype.ext
      rw [hpb_apply, hpb_apply, hproj_eq]
    rw [hpb_eq]
    exact hM_pb _ (T.projMinSet_mem a x)
  let N : ℕ := 2 * M + 1
  have hN : (N : ℤ) = 2 * (M : ℤ) + 1 := by dsimp only [N]; push_cast; ring
  refine ⟨N, by omega, ?_⟩
  let gen : Fin 2 → G := ![a ^ N, b ^ N]
  let pingSet : Fin 2 × Bool → Set T.V := fun c ↦
    match c.1, c.2 with
    | ⟨0, _⟩, true => {x : T.V | (M : ℤ) < pa x}
    | ⟨0, _⟩, false => {x : T.V | pa x < -(M : ℤ)}
    | ⟨1, _⟩, true => {x : T.V | (M : ℤ) < pb x}
    | ⟨1, _⟩, false => {x : T.V | pb x < -(M : ℤ)}
  have hping_disj : ∀ {c₁ c₂ : Fin 2 × Bool}, c₁ ≠ c₂ → ∀ x : T.V,
      x ∈ pingSet c₁ → x ∉ pingSet c₂ := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hne x hx₁ hx₂
    fin_cases i₁ <;> fin_cases i₂ <;> cases b₁ <;> cases b₂ <;>
      simp only [pingSet, Set.mem_ofPred_eq] at hx₁ hx₂
    all_goals first
      | exact hne rfl
      | omega
      | (have h1 : M < (pa x).natAbs := by omega
         have h2 := hsep_ab x h1
         omega)
  obtain ⟨y₀, hy₀⟩ := T.minSet_nonempty b
  let v₀ : T.V := T.projMinSet a y₀
  have hv₀_not : ∀ c : Fin 2 × Bool, v₀ ∉ pingSet c := by
    have hpa0 : (pa v₀).natAbs ≤ M := by
      rw [show v₀ = T.projMinSet a y₀ from rfl, hpa_proj_idem]
      exact hM_pa y₀ hy₀
    have hpb0 : (pb v₀).natAbs ≤ M := hM_pb v₀ (T.projMinSet_mem a y₀)
    rintro ⟨i, s⟩
    fin_cases i <;> cases s <;> simp only [pingSet, Set.mem_ofPred_eq] <;> omega
  let evalLetter : Fin 2 × Bool → G := fun c ↦ bif c.2 then gen c.1 else (gen c.1)⁻¹
  have hstep : ∀ (c : Fin 2 × Bool) (x : T.V),
      x ∉ pingSet (c.1, !c.2) → evalLetter c • x ∈ pingSet c := by
    rintro ⟨i, s⟩ x hx
    fin_cases i <;> cases s <;> simp only [pingSet, evalLetter, gen, Bool.cond_true,
      Bool.cond_false, Bool.not_true, Bool.not_false, Set.mem_ofPred_eq] at hx ⊢
    · change pa ((a ^ N)⁻¹ • x) < -(M : ℤ)
      have hact := hpa_zpow (-(N : ℤ)) x
      rw [zpow_neg, zpow_natCast, neg_mul] at hact
      rw [hact]
      have hmul : (N : ℤ) ≤ (N : ℤ) * (da : ℤ) := by nlinarith
      linarith
    · change (M : ℤ) < pa (a ^ N • x)
      have hact := hpa_zpow (N : ℤ) x
      rw [zpow_natCast] at hact
      rw [hact]
      have hmul : (N : ℤ) ≤ (N : ℤ) * (da : ℤ) := by nlinarith
      linarith
    · change pb ((b ^ N)⁻¹ • x) < -(M : ℤ)
      have hact := hpb_zpow (-(N : ℤ)) x
      rw [zpow_neg, zpow_natCast, neg_mul] at hact
      rw [hact]
      have hmul : (N : ℤ) ≤ (N : ℤ) * (db : ℤ) := by nlinarith
      linarith
    · change (M : ℤ) < pb (b ^ N • x)
      have hact := hpb_zpow (N : ℤ) x
      rw [zpow_natCast] at hact
      rw [hact]
      have hmul : (N : ℤ) ≤ (N : ℤ) * (db : ℤ) := by nlinarith
      linarith
  have hword : ∀ (L : List (Fin 2 × Bool)) (hL : L ≠ []), FreeGroup.IsReduced L →
      (L.map evalLetter).prod • v₀ ∈ pingSet (L.head hL) := by
    intro L
    induction L with
    | nil => intro hL; exact absurd rfl hL
    | cons c₁ rest ih =>
      intro _ hred
      cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          List.head_cons]
        exact hstep c₁ v₀ (hv₀_not (c₁.1, !c₁.2))
      | cons c₂ rest' =>
        rw [List.map_cons, List.prod_cons, mul_smul, List.head_cons]
        have hred_tail : FreeGroup.IsReduced (c₂ :: rest') := List.IsChain.tail hred
        have hchain : c₁.1 = c₂.1 → c₁.2 = c₂.2 := List.IsChain.rel hred
        have hne_inv : c₂ ≠ (c₁.1, !c₁.2) := by
          intro heq
          have h1 : c₁.1 = c₂.1 := (congrArg Prod.fst heq).symm
          have h2 : c₂.2 = !c₁.2 := congrArg Prod.snd heq
          have h3 := hchain h1
          rw [← h3] at h2
          cases hc : c₁.2 <;> simp [hc] at h2
        have htail_mem := ih (List.cons_ne_nil c₂ rest') hred_tail
        simp only [List.head_cons] at htail_mem
        exact hstep c₁ _ (hping_disj hne_inv _ htail_mem)
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hw_ne
  have hL_ne : w.toWord ≠ [] := fun h ↦ hw_ne (FreeGroup.toWord_eq_nil_iff.mp h)
  have hmem := hword w.toWord hL_ne FreeGroup.isReduced_toWord
  have heval : (FreeGroup.lift gen) w = (w.toWord.map evalLetter).prod := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    exact FreeGroup.lift_mk
  rw [← heval, hw, one_smul] at hmem
  exact hv₀_not _ hmem

/-! ### Part 4: Main Theorem for Groups with at Least Three Ends -/

/-- Every group with at least three ends is finitely generated, admits a proper almost-invariant
cut with respect to every finite symmetric generating set, and contains an embedded free subgroup
of rank two. -/
theorem exists_properCut_and_freeGroupFinTwo_of_three_le_pairEndCount
    {G : Type u} [Group G] (hend : 3 ≤ Group.pairEndCount G ⊥) :
    Group.FG G ∧
      (∀ {S : Set G}, Group.IsFiniteSymmGenSet S → ∃ A : Set G, Group.IsProperAlmostInvariant S A) ∧
      ∃ φ : FreeGroup (Fin 2) →* G, Function.Injective φ := by
  have hend2 : 2 ≤ Group.pairEndCount G ⊥ := le_trans (by decide) hend
  obtain ⟨hfg, hcut⟩ := exists_isProperAlmostInvariant_of_two_le_pairEndCount hend2
  refine ⟨hfg, hcut, ?_⟩
  obtain ⟨S₀, hS₀_gen, hS₀_fin⟩ := Group.fg_iff.mp hfg
  let S : Set G := Group.symmUnit S₀
  have hS_fin : S.Finite := (hS₀_fin.union hS₀_fin.inv).union (Set.finite_singleton 1)
  have hS_one : (1 : G) ∈ S := Group.one_mem_symmUnit S₀
  have hS_symm : S⁻¹ = S := Group.inv_symmUnit S₀
  have hS_gen : Subgroup.closure S = ⊤ := by
    rw [Group.closure_symmUnit_eq_closure, hS₀_gen]
  have hS : Group.IsFiniteSymmGenSet S := ⟨hS_fin, hS_one, hS_symm, hS_gen⟩
  obtain ⟨A₀, hA₀_min, hA₀_nested, _⟩ :=
    Group.exists_nested_minimalProperCut hS_fin hS_symm.le hS_gen (hcut hS)
  let T := Group.barycentricDunwoodyGTree hS_fin hS_symm.le hS_gen hA₀_min hA₀_nested
  have : ∀ e : T.E, Finite (MulAction.stabilizer G e) :=
    Group.finite_stabilizer_barycentricDunwoodyGTree_dart hS_fin hS_symm.le hS_gen hA₀_min
      hA₀_nested
  have hnot_ell : ¬ T.IsEllipticSubgroup ⊤ :=
    Group.not_isEllipticSubgroup_top_barycentricDunwoodyGTree hS_fin hS_symm.le hS_gen hA₀_min
      hA₀_nested
  have : Group.FG G := hfg
  obtain ⟨a, ha⟩ := T.exists_isHyperbolic_of_fg hnot_ell
  have hex_g : ∃ g : G, g • T.minSet a ≠ T.minSet a := by
    by_contra hall
    push Not at hall
    have h2 := pairEndCount_eq_two_of_smul_minSet_eq T ha hall
    rw [h2] at hend
    exact absurd hend (by decide)
  obtain ⟨g, hg⟩ := hex_g
  let b : G := g * a * g⁻¹
  have hb : T.IsHyperbolic b := isHyperbolic_conj T ha
  have hlen : T.translationLength b = T.translationLength a := T.translationLength_conj a g
  have hne : T.minSet b ≠ T.minSet a := by
    rw [show b = g * a * g⁻¹ from rfl, T.minSet_conj]
    exact hg
  have hfin : (T.minSet a ∩ T.minSet b).Finite :=
    finite_minSet_inter_of_ne T ha hb hlen hne
  obtain ⟨N, _, hinj⟩ := exists_freeGroupFinTwo_injective_of_finite_minSet_inter T ha hb hfin
  exact ⟨FreeGroup.lift ![a ^ N, b ^ N], hinj⟩

end PaperLib.GroupTheory.Geometric

end
