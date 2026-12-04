module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.Topology.TopologicalSpace.ComplementPolyhedralProduct.DiscreteCone
public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic

import PaperLib.AlgebraicTopology.Homotopy.EilenbergMacLane.OpenCoverGluing
import PaperLib.Topology.ComplementPolyhedralProduct.Functoriality
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyGroup.Product
import TauCeti.Topology.Homotopy.HomotopyGroup.TotallyDisconnected

/-!
# Flag Asphericity for Discrete-Cone Polyhedral Products

For a finite abstract simplicial complex $K$ on vertex set $\iota$ and a family of nonempty
discrete sets $(\Lambda_i)_{i \in \iota}$, this module proves that the polyhedral product
$(C(\Lambda), B(\Lambda))^K$ of discrete cones modulo their discrete bases is aspherical whenever
$K$ is a flag complex, using only standard Lean axioms.

## Main results

- `PaperLib.TopologicalSpace.pathConnectedSpace_polyhedralProduct`: every polyhedral product over a
  finite simplicial complex with path-connected ambient factors and nonempty base subsets is
  path-connected.
- `PaperLib.TopologicalSpace.discreteTopology_baseSet`: the base subspace
  $B(\Lambda) \subseteq C(\Lambda)$ carries the discrete topology.
- `PaperLib.TopologicalSpace.locallyPathConnectedSpace_polyhedralProduct_discreteCone`: local
  path-connectedness of $(C(\Lambda), B(\Lambda))^K$.
- `PaperLib.TopologicalSpace.semilocallySimplyConnectedSpace_polyhedralProduct_discreteCone`:
  semilocal simple connectivity of $(C(\Lambda), B(\Lambda))^K$.
- `PaperLib.TopologicalSpace.isAspherical_polyhedralProduct_discreteCone_of_isFlag_type0`:
  asphericity of $(C(\Lambda), B(\Lambda))^K$ in universe `Type 0` by induction on vertex
  cardinality via Whitehead's open-cover gluing theorem.
- `PaperLib.TopologicalSpace.isAspherical_polyhedralProduct_discreteCone_of_isFlag`:
  universe-polymorphic asphericity of $(C(\Lambda), B(\Lambda))^K$ via compact ray-finiteness
  reduction to `Type 0`.

## References

- M. W. Davis, *Right-angularity, flag complexes, asphericity*, Geom. Dedicata 159 (2012),
  239--262.
- V. M. Buchstaber and T. E. Panov, *Toric Topology*, Math. Surveys Monogr. 204, Amer. Math. Soc.,
  2015.
-/

public section

open TopologicalSpace
open scoped unitInterval Topology

namespace PaperLib.TopologicalSpace

universe u v

/-! ### 1. Path-connectedness of polyhedral products -/

private lemma empty_mem_faceIdeal_asc {ι : Type u} (K : AbstractSimplicialComplex ι) :
    (∅ : Set ι) ∈ K.faceIdeal := by
  rw [AbstractSimplicialComplex.faceIdeal_def]
  exact K.toPreAbstractSimplicialComplex.empty_mem_faceIdeal

private lemma singleton_mem_faceIdeal_asc {ι : Type u} (K : AbstractSimplicialComplex ι)
    (i : ι) : ({i} : Set ι) ∈ K.faceIdeal := by
  have h : (({i} : Finset ι) : Set ι) ∈ K.faceIdeal :=
    AbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (Or.inr (K.singleton_mem i))
  simpa using h

private lemma base_mem_baseSet {Λ : Type*} (a : Λ) :
    DiscreteCone.base a ∈ DiscreteCone.baseSet Λ := by
  rw [DiscreteCone.baseSet_def]
  exact ⟨a, rfl⟩

/-- A polyhedral product over an abstract simplicial complex on a finite vertex set is
path-connected whenever every ambient factor is path-connected and every base subset is nonempty.
-/
theorem pathConnectedSpace_polyhedralProduct {ι : Type u} [Finite ι]
    {X : ι → Type v} [∀ i, TopologicalSpace (X i)] [∀ i, PathConnectedSpace (X i)]
    {B : ∀ i, Set (X i)} (hB : ∀ i, (B i).Nonempty) (K : AbstractSimplicialComplex ι) :
    PathConnectedSpace (polyhedralProduct B K.faceIdeal) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let b₀ : ∀ i, X i := fun i ↦ (hB i).some
  have hb₀ : ∀ i, b₀ i ∈ B i := fun i ↦ (hB i).some_mem
  have hb₀_mem : b₀ ∈ polyhedralProduct B K.faceIdeal := by
    rw [mem_polyhedralProduct_iff]
    have hsupp : polyhedralSupport B b₀ = ∅ := by
      ext i
      simp [hb₀ i]
    rw [hsupp]
    exact empty_mem_faceIdeal_asc K
  let z₀ : polyhedralProduct B K.faceIdeal := ⟨b₀, hb₀_mem⟩
  have hstep1 : ∀ z : polyhedralProduct B K.faceIdeal,
      ∃ z' : polyhedralProduct B K.faceIdeal, (∀ i, z'.1 i ∈ B i) ∧ Joined z z' := by
    intro z
    let y : ∀ i, X i := fun i ↦ if z.1 i ∈ B i then z.1 i else b₀ i
    have hyB : ∀ i, y i ∈ B i := fun i ↦ by
      dsimp only [y]; split_ifs with h
      · exact h
      · exact hb₀ i
    have hy_mem : y ∈ polyhedralProduct B K.faceIdeal := by
      rw [mem_polyhedralProduct_iff]
      have hsupp : polyhedralSupport B y = ∅ := by
        ext i; simp [hyB i]
      rw [hsupp]
      exact empty_mem_faceIdeal_asc K
    let γ : ∀ i, Path (z.1 i) (y i) := fun i ↦
      if h : z.1 i ∈ B i then
        (Path.refl (z.1 i)).cast rfl (by simp [y, h])
      else
        (PathConnectedSpace.somePath (z.1 i) (b₀ i)).cast rfl (by simp [y, h])
    have hγ_mem : ∀ t : I, (fun i ↦ γ i t) ∈ polyhedralProduct B K.faceIdeal := by
      intro t
      rw [mem_polyhedralProduct_iff]
      apply K.faceIdeal.lower _ (mem_polyhedralProduct_iff.mp z.2)
      intro i hi
      simp only [mem_polyhedralSupport_iff] at hi ⊢
      intro hzB
      apply hi
      dsimp only [γ]
      split_ifs
      simpa using hzB
    refine ⟨⟨y, hy_mem⟩, hyB, ⟨{
      toFun := fun t ↦ ⟨fun i ↦ γ i t, hγ_mem t⟩
      continuous_toFun :=
        Continuous.subtype_mk (continuous_pi fun i ↦ (γ i).continuous) _
      source' := Subtype.ext (funext fun i ↦ (γ i).source)
      target' := Subtype.ext (funext fun i ↦ (γ i).target) }⟩⟩
  have hstep2 : ∀ (S : Finset ι) (y : ∀ i, X i) (hyB : ∀ i, y i ∈ B i)
      (hy_mem : y ∈ polyhedralProduct B K.faceIdeal),
      (∀ i, i ∉ S → y i = b₀ i) → Joined (⟨y, hy_mem⟩ : polyhedralProduct B K.faceIdeal) z₀ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro y _ hy_mem heq
      have hyeq : (⟨y, hy_mem⟩ : polyhedralProduct B K.faceIdeal) = z₀ :=
        Subtype.ext (funext fun i ↦ heq i (Finset.notMem_empty i))
      rw [hyeq]
    | @insert j S hj ih =>
      intro y hyB hy_mem heq
      let y' : ∀ i, X i := Function.update y j (b₀ j)
      have hy'B : ∀ i, y' i ∈ B i := fun i ↦ by
        by_cases hi : i = j
        · subst hi; simp [y', hb₀]
        · simp [y', hi, hyB i]
      have hy'_mem : y' ∈ polyhedralProduct B K.faceIdeal := by
        rw [mem_polyhedralProduct_iff]
        have hsupp : polyhedralSupport B y' = ∅ := by
          ext i; simp [hy'B i]
        rw [hsupp]
        exact empty_mem_faceIdeal_asc K
      have hrest : ∀ i, i ∉ S → y' i = b₀ i := by
        intro i hiS
        by_cases hij : i = j
        · subst hij; simp [y']
        · simp only [y', Function.update_of_ne hij]
          exact heq i (by simp [hij, hiS])
      let p : Path (y j) (b₀ j) := PathConnectedSpace.somePath (y j) (b₀ j)
      have hp_mem : ∀ t : I, Function.update y j (p t) ∈ polyhedralProduct B K.faceIdeal := by
        intro t
        rw [mem_polyhedralProduct_iff]
        apply K.faceIdeal.lower _ (singleton_mem_faceIdeal_asc K j)
        intro i hi
        simp only [mem_polyhedralSupport_iff] at hi
        by_contra hij
        have hij' : i ≠ j := by simpa using hij
        exact hi (by simp [Function.update_of_ne hij', hyB i])
      have hcont : Continuous (fun t : I ↦ Function.update y j (p t)) := by
        refine continuous_pi fun i ↦ ?_
        by_cases hij : i = j
        · subst hij
          simpa only [Function.update_self] using p.continuous
        · simp only [Function.update_of_ne hij]
          exact continuous_const
      have hjoin_one : Joined (⟨y, hy_mem⟩ : polyhedralProduct B K.faceIdeal) ⟨y', hy'_mem⟩ :=
        ⟨{ toFun := fun t ↦ ⟨Function.update y j (p t), hp_mem t⟩
           continuous_toFun := hcont.subtype_mk _
           source' := Subtype.ext (by ext i; by_cases hij : i = j <;> simp [hij, p.source])
           target' := Subtype.ext (by ext i; by_cases hij : i = j <;> simp [hij, y', p.target]) }⟩
      exact hjoin_one.trans (ih y' hy'B hy'_mem hrest)
  have hto₀ : ∀ z : polyhedralProduct B K.faceIdeal, Joined z z₀ := by
    intro z
    obtain ⟨z', hz'B, hzz'⟩ := hstep1 z
    exact hzz'.trans (hstep2 Finset.univ z'.1 hz'B z'.2 fun i hi ↦ (hi (Finset.mem_univ i)).elim)
  exact ⟨⟨z₀⟩, fun x y ↦ (hto₀ x).trans (hto₀ y).symm⟩

/-! ### 2. Local contractibility, local path-connectedness, and semilocal simple connectivity -/

/-- The base subspace `DiscreteCone.baseSet Λ` carries the discrete topology. -/
theorem discreteTopology_baseSet (Λ : Type u) :
    DiscreteTopology (DiscreteCone.baseSet Λ) := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨w, hw⟩
  rw [DiscreteCone.baseSet_def] at hw
  rcases hw with ⟨a, rfl⟩
  have hEq : ({⟨DiscreteCone.base a, base_mem_baseSet a⟩} : Set (DiscreteCone.baseSet Λ)) =
      Subtype.val ⁻¹' DiscreteCone.raySet a := by
    ext ⟨x, hx⟩
    rw [DiscreteCone.baseSet_def] at hx
    rcases hx with ⟨b, rfl⟩
    simp only [Set.mem_singleton_iff, Subtype.mk.injEq, Set.mem_preimage,
      DiscreteCone.base_def, DiscreteCone.mk_mem_raySet_iff, DiscreteCone.mk_eq_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨rfl, _⟩)
      · exact absurd h1 one_ne_zero
      · exact ⟨rfl, by norm_num⟩
    · rintro ⟨rfl, _⟩
      exact Or.inr ⟨rfl, trivial⟩
  rw [hEq]
  exact (DiscreteCone.isOpen_raySet a).preimage continuous_subtype_val

/-- Every open neighborhood of a point in `DiscreteCone Λ` contains an open neighborhood admitting
a contraction to that point which preserves `baseSet Λ`. -/
private lemma exists_isOpen_basePreserving_contraction {Λ : Type v} [Nonempty Λ]
    {w₀ : DiscreteCone Λ} {U : Set (DiscreteCone Λ)} (hU : IsOpen U) (hw₀ : w₀ ∈ U) :
    ∃ (O : Set (DiscreteCone Λ)) (hw₀O : w₀ ∈ O) (H : C(I × O, O)),
      IsOpen O ∧ O ⊆ U ∧
      (∀ w : O, H (0, w) = w) ∧
      (∀ w : O, H (1, w) = ⟨w₀, hw₀O⟩) ∧
      (∀ (t : I) (w : O), w.1 ∈ DiscreteCone.baseSet Λ →
        (H (t, w)).1 ∈ DiscreteCone.baseSet Λ) := by
  by_cases hrad : (DiscreteCone.radius w₀ : ℝ) = 0
  · have hw₀_apex : w₀ = DiscreteCone.apex :=
      DiscreteCone.eq_apex_iff.mpr (Subtype.ext hrad)
    have hε_ex : ∀ a : Λ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
        ∀ t : I, (t : ℝ) < ε → DiscreteCone.mk a t ∈ U := by
      intro a
      have hopen_a : IsOpen {t : I | DiscreteCone.mk a t ∈ U} :=
        DiscreteCone.isOpen_iff.mp hU a
      have h0_mem : (0 : I) ∈ {t : I | DiscreteCone.mk a t ∈ U} := by
        simpa [DiscreteCone.mk_zero, ← hw₀_apex] using hw₀
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen_a 0 h0_mem
      refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, min_le_right _ _, fun t ht ↦ hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
        abs_of_nonneg t.2.1]
      exact lt_of_lt_of_le ht (min_le_left _ _)
    choose ε hε_pos hε_le hε_sub using hε_ex
    let O : Set (DiscreteCone Λ) :=
      {w | ∀ (a : Λ) (t : I), w = DiscreteCone.mk a t → (t : ℝ) < ε a}
    have hw₀O : w₀ ∈ O := by
      intro a t hEq
      have hrad_t : (t : ℝ) = 0 := by
        have := congrArg (fun x ↦ (DiscreteCone.radius x : ℝ)) hEq
        simpa [hrad] using this.symm
      rw [hrad_t]
      exact hε_pos a
    have hO_open : IsOpen O := by
      rw [DiscreteCone.isOpen_iff]
      intro a
      have hEq : {t : I | DiscreteCone.mk a t ∈ O} = {t : I | (t : ℝ) < ε a} := by
        ext t
        simp only [Set.mem_ofPred_eq, O]
        constructor
        · intro h; exact h a t rfl
        · intro ht b s hbs
          rcases DiscreteCone.mk_eq_iff.mp hbs with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · exact hε_pos b
          · exact ht
      rw [hEq]
      exact isOpen_lt continuous_subtype_val continuous_const
    have hO_sub : O ⊆ U := by
      intro w hw
      refine DiscreteCone.ind (fun a t ht ↦ ?_) w hw
      exact hε_sub a t (ht a t rfl)
    have hscale_mem : ∀ (s : I) (w : O),
        DiscreteCone.scale (unitInterval.symm s, w.1) ∈ O := by
      intro s w a t hEq
      have hgen : ∀ x : DiscreteCone Λ, x ∈ O →
          DiscreteCone.scale (unitInterval.symm s, x) = DiscreteCone.mk a t → (t : ℝ) < ε a := by
        refine DiscreteCone.ind fun b r hx hst ↦ ?_
        rw [DiscreteCone.scale_mk] at hst
        rcases DiscreteCone.mk_eq_iff.mp hst with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · exact hε_pos a
        · calc ((unitInterval.symm s * r : I) : ℝ)
              = (unitInterval.symm s : ℝ) * (r : ℝ) := rfl
            _ ≤ 1 * (r : ℝ) := mul_le_mul_of_nonneg_right (unitInterval.symm s).2.2 r.2.1
            _ = (r : ℝ) := one_mul _
            _ < ε b := hx b r rfl
      exact hgen w.1 w.2 hEq
    let H : C(I × O, O) :=
      ⟨fun p ↦ ⟨DiscreteCone.scale (unitInterval.symm p.1, p.2.1), hscale_mem p.1 p.2⟩,
       (DiscreteCone.scale.continuous.comp
         ((unitInterval.continuous_symm.comp continuous_fst).prodMk
           (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    refine ⟨O, hw₀O, H, hO_open, hO_sub, ?_, ?_, ?_⟩
    · intro w; apply Subtype.ext; simp [H]
    · intro w; apply Subtype.ext; simp [H, hw₀_apex]
    · intro _ w hwB
      rw [DiscreteCone.baseSet_def] at hwB
      rcases hwB with ⟨a, ha⟩
      exfalso
      have hlt : (1 : ℝ) < ε a := w.2 a 1 (by simpa [DiscreteCone.base_def] using ha.symm)
      exact not_lt_of_ge (hε_le a) hlt
  · have hrad_pos : 0 < (DiscreteCone.radius w₀ : ℝ) :=
      lt_of_le_of_ne (DiscreteCone.radius w₀).2.1 (Ne.symm hrad)
    let a : Λ := DiscreteCone.rayOfRadiusPos w₀ hrad_pos
    let r : I := DiscreteCone.radius w₀
    have hw₀_eq : DiscreteCone.mk a r = w₀ := DiscreteCone.mk_rayOfRadiusPos w₀ hrad_pos
    have hopen_a : IsOpen {t : I | DiscreteCone.mk a t ∈ U} :=
      DiscreteCone.isOpen_iff.mp hU a
    have hr_mem : r ∈ {t : I | DiscreteCone.mk a t ∈ U} := by simpa [hw₀_eq] using hw₀
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen_a r hr_mem
    let δ' : ℝ := min (δ / 2) ((r : ℝ) / 2)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos hrad_pos)
    let δ₁ : ℝ := if (r : ℝ) < 1 then min δ' ((1 - (r : ℝ)) / 2) else δ'
    have hδ₁_pos : 0 < δ₁ := by
      dsimp only [δ₁]; split_ifs with hlt
      · exact lt_min hδ'_pos (half_pos (sub_pos.mpr hlt))
      · exact hδ'_pos
    have hδ₁_le : δ₁ ≤ δ' := by
      dsimp only [δ₁]; split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hδ₁_lt_δ : δ₁ < δ :=
      lt_of_le_of_lt (hδ₁_le.trans (min_le_left _ _)) (half_lt_self hδ_pos)
    have hδ₁_lt_r : δ₁ < (r : ℝ) :=
      lt_of_le_of_lt (hδ₁_le.trans (min_le_right _ _)) (half_lt_self hrad_pos)
    let l : ℝ := (r : ℝ) - δ₁
    let u : ℝ := (r : ℝ) + δ₁
    let J : Set I := {t : I | l < (t : ℝ) ∧ (t : ℝ) < u}
    have hJ_open : IsOpen J :=
      (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
    have hr_J : r ∈ J := ⟨by linarith, by linarith⟩
    have hJ_pos : ∀ t ∈ J, 0 < (t : ℝ) := fun t ht ↦ lt_trans (sub_pos.mpr hδ₁_lt_r) ht.1
    have hJ_sub : ∀ t ∈ J, DiscreteCone.mk a t ∈ U := by
      intro t ht
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    let O : Set (DiscreteCone Λ) := {w | ∃ t ∈ J, w = DiscreteCone.mk a t}
    have hw₀O : w₀ ∈ O := ⟨r, hr_J, hw₀_eq.symm⟩
    have hO_sub : O ⊆ U := by
      rintro w ⟨t, ht, rfl⟩
      exact hJ_sub t ht
    have hO_open : IsOpen O := by
      rw [DiscreteCone.isOpen_iff]
      intro b
      by_cases hba : b = a
      · subst hba
        have hEq : {t : I | DiscreteCone.mk a t ∈ O} = J := by
          ext t
          simp only [Set.mem_ofPred_eq, O]
          constructor
          · rintro ⟨t', ht', hmk⟩
            rcases DiscreteCone.mk_eq_iff.mp hmk with ⟨_, ht'0⟩ | ⟨_, rfl⟩
            · exact absurd (by simp [ht'0] : (t' : ℝ) = 0) (ne_of_gt (hJ_pos t' ht'))
            · exact ht'
          · intro ht; exact ⟨t, ht, rfl⟩
        rw [hEq]
        exact hJ_open
      · have hEq : {t : I | DiscreteCone.mk b t ∈ O} = ∅ := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, O]
          rintro ⟨t', ht', hmk⟩
          rcases DiscreteCone.mk_eq_iff.mp hmk with ⟨_, ht'0⟩ | ⟨hba', _⟩
          · exact absurd (by simp [ht'0] : (t' : ℝ) = 0) (ne_of_gt (hJ_pos t' ht'))
          · exact hba hba'
        rw [hEq]
        exact isOpen_empty
    have hrad_J : ∀ w : O, DiscreteCone.radius w.1 ∈ J := by
      rintro ⟨w, ⟨t, ht, rfl⟩⟩
      simpa using ht
    have hval_mem_I : ∀ (s : I) (w : O),
        (1 - (s : ℝ)) * (DiscreteCone.radius w.1 : ℝ) + (s : ℝ) * (r : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      intro s w
      have hs0 : 0 ≤ (s : ℝ) := s.2.1
      have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
      have hw0 : 0 ≤ (DiscreteCone.radius w.1 : ℝ) := (DiscreteCone.radius w.1).2.1
      have hw1 : (DiscreteCone.radius w.1 : ℝ) ≤ 1 := (DiscreteCone.radius w.1).2.2
      have hr0 : 0 ≤ (r : ℝ) := r.2.1
      have hr1 : (r : ℝ) ≤ 1 := r.2.2
      constructor
      · positivity
      · nlinarith
    have hval_mem_J : ∀ (s : I) (w : O),
        (⟨(1 - (s : ℝ)) * (DiscreteCone.radius w.1 : ℝ) + (s : ℝ) * (r : ℝ),
          hval_mem_I s w⟩ : I) ∈ J := by
      intro s w
      have hwJ := hrad_J w
      have hs0 : 0 ≤ (s : ℝ) := s.2.1
      have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
      constructor <;> dsimp only [Subtype.coe_mk] <;> nlinarith [hwJ.1, hwJ.2, hr_J.1, hr_J.2]
    let interp : C(I × O, I) :=
      ⟨fun p ↦ ⟨(1 - (p.1 : ℝ)) * (DiscreteCone.radius p.2.1 : ℝ) + (p.1 : ℝ) * (r : ℝ),
        hval_mem_I p.1 p.2⟩,
       ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
         (continuous_subtype_val.comp
           (DiscreteCone.radius.continuous.comp
             (continuous_subtype_val.comp continuous_snd))) |>.add
         ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).subtype_mk _⟩
    let H : C(I × O, O) :=
      ⟨fun p ↦ ⟨DiscreteCone.mk a (interp p), ⟨interp p, hval_mem_J p.1 p.2, rfl⟩⟩,
       ((DiscreteCone.continuous_mk a).comp interp.continuous).subtype_mk _⟩
    refine ⟨O, hw₀O, H, hO_open, hO_sub, ?_, ?_, ?_⟩
    · rintro ⟨w, ⟨t, ht, rfl⟩⟩
      apply Subtype.ext
      simp [H, interp]
    · intro w
      apply Subtype.ext
      have h1 : interp (1, w) = r := by apply Subtype.ext; simp [interp]
      simp [H, h1, hw₀_eq]
    · intro s w hwB
      rw [DiscreteCone.mem_baseSet_iff] at hwB ⊢
      have hr_eq_one : (r : ℝ) = 1 := by
        by_contra hne
        have hlt : (r : ℝ) < 1 := lt_of_le_of_ne r.2.2 hne
        have hu_lt : u < 1 := by
          have : δ₁ ≤ (1 - (r : ℝ)) / 2 := by
            dsimp only [δ₁]; split_ifs; exact min_le_right _ _
          linarith
        have h1_lt : (1 : ℝ) < u := by
          have := (hrad_J w).2
          simpa [hwB] using this
        linarith
      apply Subtype.ext
      simp [H, interp, hwB, hr_eq_one]

/-- Every point of `(DiscreteCone Λ, baseSet Λ)^K` admits a basis of contractible open
neighborhoods. -/
private lemma exists_isOpen_contractible_polyhedralProduct_discreteCone
    {ι : Type u} [Finite ι] {Λ : ι → Type v} [∀ i, Nonempty (Λ i)]
    (K : AbstractSimplicialComplex ι)
    (z : polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal)
    {W : Set (polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal)}
    (hW : IsOpen W) (hzW : z ∈ W) :
    ∃ O : Set (polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal),
      IsOpen O ∧ z ∈ O ∧ O ⊆ W ∧ ContractibleSpace O := by
  classical
  let Z := polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal
  rw [isOpen_induced_iff] at hW
  obtain ⟨W', hW'_open, rfl⟩ := hW
  obtain ⟨I₀, U, hU_open, hU_sub⟩ := isOpen_pi_iff.mp hW'_open z.1 hzW
  have hV_ex : ∀ i : ι, ∃ V : Set (DiscreteCone (Λ i)),
      IsOpen V ∧ z.1 i ∈ V ∧ (i ∈ I₀ → V ⊆ U i) := by
    intro i
    by_cases hi : i ∈ I₀
    · exact ⟨U i, (hU_open i hi).1, (hU_open i hi).2, fun _ ↦ Set.Subset.rfl⟩
    · exact ⟨Set.univ, isOpen_univ, trivial, fun h ↦ (hi h).elim⟩
  choose V hV_open hzV hV_sub using hV_ex
  have hO_ex : ∀ i : ι, ∃ (O : Set (DiscreteCone (Λ i))) (hzO : z.1 i ∈ O)
      (H : C(I × O, O)), IsOpen O ∧ O ⊆ V i ∧
      (∀ w : O, H (0, w) = w) ∧
      (∀ w : O, H (1, w) = ⟨z.1 i, hzO⟩) ∧
      (∀ (t : I) (w : O), w.1 ∈ DiscreteCone.baseSet (Λ i) →
        (H (t, w)).1 ∈ DiscreteCone.baseSet (Λ i)) :=
    fun i ↦ exists_isOpen_basePreserving_contraction (hV_open i) (hzV i)
  choose O_i hzO_i H_i hO_i_open hO_i_sub hH0 hH1 hHbase using hO_ex
  let O : Set Z := Subtype.val ⁻¹' (Set.pi Set.univ O_i)
  have hO_open : IsOpen O :=
    (isOpen_set_pi (Set.toFinite Set.univ) fun i _ ↦ hO_i_open i).preimage continuous_subtype_val
  have hzO : z ∈ O := fun i _ ↦ hzO_i i
  have hO_sub : O ⊆ Subtype.val ⁻¹' W' := by
    intro x hx
    apply hU_sub
    intro i hi
    exact hV_sub i hi (hO_i_sub i (hx i trivial))
  have hH_mem_Z : ∀ (s : I) (x : O),
      (fun i ↦ (H_i i (s, ⟨x.1.1 i, x.2 i trivial⟩)).1) ∈ Z := by
    intro s x
    rw [mem_polyhedralProduct_iff]
    apply K.faceIdeal.lower _ (mem_polyhedralProduct_iff.mp x.1.2)
    intro i hi
    simp only [mem_polyhedralSupport_iff] at hi ⊢
    intro hxB
    exact hi (hHbase i s ⟨x.1.1 i, x.2 i trivial⟩ hxB)
  have hH_mem_O : ∀ (s : I) (x : O),
      (⟨fun i ↦ (H_i i (s, ⟨x.1.1 i, x.2 i trivial⟩)).1, hH_mem_Z s x⟩ : Z) ∈ O :=
    fun s x i _ ↦ (H_i i (s, ⟨x.1.1 i, x.2 i trivial⟩)).2
  have hH_cont : Continuous (fun p : I × O ↦
      (⟨⟨fun i ↦ (H_i i (p.1, ⟨p.2.1.1 i, p.2.2 i trivial⟩)).1, hH_mem_Z p.1 p.2⟩,
        hH_mem_O p.1 p.2⟩ : O)) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _) _
    have hcoord : Continuous (fun p : I × O ↦ (⟨p.2.1.1 i, p.2.2 i trivial⟩ : O_i i)) :=
      ((continuous_apply i).comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    exact continuous_subtype_val.comp ((H_i i).continuous.comp (continuous_fst.prodMk hcoord))
  have hContr : ContractibleSpace O :=
    ⟨⟨{ toFun := ContinuousMap.const _ ()
        invFun := ContinuousMap.const _ ⟨z, hzO⟩
        left_inv := ⟨{
          toFun := fun p ↦
            ⟨⟨fun i ↦ (H_i i (unitInterval.symm p.1, ⟨p.2.1.1 i, p.2.2 i trivial⟩)).1,
              hH_mem_Z (unitInterval.symm p.1) p.2⟩, hH_mem_O (unitInterval.symm p.1) p.2⟩
          continuous_toFun :=
            hH_cont.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
          map_zero_left := fun x ↦ by
            apply Subtype.ext; apply Subtype.ext; ext i
            simpa using congrArg Subtype.val (hH1 i ⟨x.1.1 i, x.2 i trivial⟩)
          map_one_left := fun x ↦ by
            apply Subtype.ext; apply Subtype.ext; ext i
            simpa using congrArg Subtype.val (hH0 i ⟨x.1.1 i, x.2 i trivial⟩) }⟩
        right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩
  exact ⟨O, hO_open, hzO, hO_sub, hContr⟩

/-- Every polyhedral product `(DiscreteCone Λ, baseSet Λ)^K` over a finite simplicial complex is
locally path-connected. -/
theorem locallyPathConnectedSpace_polyhedralProduct_discreteCone
    {ι : Type u} [Finite ι] {Λ : ι → Type v} [∀ i, Nonempty (Λ i)]
    (K : AbstractSimplicialComplex ι) :
    LocallyPathConnectedSpace
      (polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal) := by
  refine ⟨fun z ↦ Filter.hasBasis_self.mpr fun t ht ↦ ?_⟩
  obtain ⟨W, hWt, hWopen, hzW⟩ := mem_nhds_iff.mp ht
  obtain ⟨O, hOopen, hzO, hOW, _⟩ :=
    exists_isOpen_contractible_polyhedralProduct_discreteCone K z hWopen hzW
  exact ⟨O, hOopen.mem_nhds hzO, isPathConnected_iff_pathConnectedSpace.mpr inferInstance,
    hOW.trans hWt⟩

/-- Every polyhedral product `(DiscreteCone Λ, baseSet Λ)^K` over a finite simplicial complex is
semilocally simply connected. -/
theorem semilocallySimplyConnectedSpace_polyhedralProduct_discreteCone
    {ι : Type u} [Finite ι] {Λ : ι → Type v} [∀ i, Nonempty (Λ i)]
    (K : AbstractSimplicialComplex ι) :
    TauCeti.SemilocallySimplyConnectedSpace
      (polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal) := by
  refine TauCeti.SemilocallySimplyConnectedSpace.of_forall_exists_mem_nhds_isSimplyConnected
    fun z ↦ ?_
  obtain ⟨O, hOopen, hzO, _, _⟩ :=
    exists_isOpen_contractible_polyhedralProduct_discreteCone K z isOpen_univ trivial
  exact ⟨O, hOopen.mem_nhds hzO, (inferInstance : SimplyConnectedSpace O)⟩

/-! ### 3. Inductive asphericity in `Type 0` -/

private lemma isFlag_restrict {ι : Type*} {K : AbstractSimplicialComplex ι}
    (hK : K.IsFlag) (S : Set ι) : (K.restrict S).IsFlag := by
  have hEq : K = K.oneSkeleton.cliqueComplex :=
    (AbstractSimplicialComplex.flagClosure_eq_self_iff.mpr hK).symm
  rw [hEq, SimpleGraph.restrict_cliqueComplex]
  exact SimpleGraph.isFlag_cliqueComplex _

/-- Coordinate projection from a polyhedral product onto the induced full subcomplex on `S`. -/
private def restrictProj {ι : Type u} {Λ : ι → Type v} (K : AbstractSimplicialComplex ι)
    (S : Set ι) :
    C(polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal,
      polyhedralProduct (fun i : S ↦ DiscreteCone.baseSet (Λ i.1)) (K.restrict S).faceIdeal) where
  toFun z := ⟨fun i ↦ z.1 i.1, by
    classical
    rw [mem_polyhedralProduct_iff, AbstractSimplicialComplex.mem_faceIdeal_iff]
    intro f hf hf_sub
    rw [AbstractSimplicialComplex.mem_restrict_iff]
    refine (AbstractSimplicialComplex.mem_faceIdeal_iff.mp
      (mem_polyhedralProduct_iff.mp z.2)) (hf.image _) ?_
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    rcases hx with ⟨j, hj, rfl⟩
    exact hf_sub hj⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_pi fun i ↦ (continuous_apply i.1).comp continuous_subtype_val) _

/-- In a product `X × Y` where `π_1(X)` is trivial, projection onto the second factor induces an
injective map on `π_1`. -/
private lemma injective_map_snd_of_subsingleton {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    [Subsingleton (π_ 1 X x)] :
    Function.Injective
      (HomotopyGroup.map (N := Fin 1) (ContinuousMap.snd : C(X × Y, Y))
        (rfl : ContinuousMap.snd (x, y) = y)) := by
  intro a b hab
  apply (HomotopyGroup.prodEquiv x y).injective
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · simp only [HomotopyGroup.prodEquiv_apply]
    exact hab

/-- The open interval `(0, 1) ⊆ I` is contractible. -/
private lemma contractibleSpace_Ioo_unitInterval :
    ContractibleSpace (Set.Ioo (0 : I) 1) := by
  let mid : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  have hmid : mid ∈ Set.Ioo (0 : I) 1 := by
    refine ⟨Subtype.coe_lt_coe.mp ?_, Subtype.coe_lt_coe.mp ?_⟩ <;> norm_num [mid]
  have hmemI : ∀ (s : I) (t : Set.Ioo (0 : I) 1),
      (1 - (s : ℝ)) * (t.1 : ℝ) + (s : ℝ) * (mid : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro s t
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
    have ht0 : 0 ≤ (t.1 : ℝ) := t.1.2.1
    have ht1 : (t.1 : ℝ) ≤ 1 := t.1.2.2
    have hm0 : 0 ≤ (mid : ℝ) := mid.2.1
    have hm1 : (mid : ℝ) ≤ 1 := mid.2.2
    constructor
    · positivity
    · nlinarith
  have hmemIoo : ∀ (s : I) (t : Set.Ioo (0 : I) 1),
      (⟨(1 - (s : ℝ)) * (t.1 : ℝ) + (s : ℝ) * (mid : ℝ), hmemI s t⟩ : I) ∈ Set.Ioo (0 : I) 1 := by
    intro s t
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
    have ht0 : (0 : ℝ) < (t.1 : ℝ) := Subtype.coe_lt_coe.mpr t.2.1
    have ht1 : (t.1 : ℝ) < 1 := Subtype.coe_lt_coe.mpr t.2.2
    have hm0 : (0 : ℝ) < (mid : ℝ) := by norm_num [mid]
    have hm1 : (mid : ℝ) < 1 := by norm_num [mid]
    refine ⟨Subtype.coe_lt_coe.mp ?_, Subtype.coe_lt_coe.mp ?_⟩ <;>
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one] <;>
      rcases eq_or_lt_of_le hs0 with hs0' | hs0'
    · rw [← hs0']; linarith
    · nlinarith
    · rw [← hs0']; linarith
    · nlinarith
  have hcont : Continuous (fun p : I × Set.Ioo (0 : I) 1 ↦
      (⟨⟨(1 - (p.1 : ℝ)) * (p.2.1 : ℝ) + (p.1 : ℝ) * (mid : ℝ), hmemI p.1 p.2⟩,
        hmemIoo p.1 p.2⟩ : Set.Ioo (0 : I) 1)) :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).subtype_mk _
      |>.subtype_mk _
  exact ⟨⟨{
    toFun := ContinuousMap.const _ ()
    invFun := ContinuousMap.const _ ⟨mid, hmid⟩
    left_inv := ⟨{
      toFun := fun p ↦
        ⟨⟨(1 - (unitInterval.symm p.1 : ℝ)) * (p.2.1 : ℝ) + (unitInterval.symm p.1 : ℝ) * (mid : ℝ),
          hmemI (unitInterval.symm p.1) p.2⟩, hmemIoo (unitInterval.symm p.1) p.2⟩
      continuous_toFun :=
        hcont.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun _ ↦ by apply Subtype.ext; apply Subtype.ext; simp
      map_one_left := fun _ ↦ by apply Subtype.ext; apply Subtype.ext; simp }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

/-- The punctured open cone `{w | 0 < radius w < 1}` is homeomorphic to
`DiscreteCone.baseSet Λ × Set.Ioo (0 : I) 1`. -/
private noncomputable def radiusIooHomeomorph (Λ : Type v) :
    {w : DiscreteCone Λ | 0 < (DiscreteCone.radius w : ℝ) ∧ (DiscreteCone.radius w : ℝ) < 1} ≃ₜ
      DiscreteCone.baseSet Λ × Set.Ioo (0 : I) 1 where
  toFun w :=
    (⟨DiscreteCone.base (DiscreteCone.rayOfRadiusPos w.1 w.2.1), base_mem_baseSet _⟩,
     ⟨DiscreteCone.radius w.1,
       Set.mem_Ioo.mpr ⟨Subtype.coe_lt_coe.mp w.2.1, Subtype.coe_lt_coe.mp w.2.2⟩⟩)
  invFun p :=
    ⟨DiscreteCone.mk (DiscreteCone.rayOfRadiusPos p.1.1 (by
        rw [DiscreteCone.mem_baseSet_iff.mp p.1.2]; norm_num)) p.2.1,
     by
      change 0 < (DiscreteCone.radius _ : ℝ) ∧ (DiscreteCone.radius _ : ℝ) < 1
      rw [DiscreteCone.radius_mk]
      exact ⟨Subtype.coe_lt_coe.mpr (Set.mem_Ioo.mp p.2.2).1,
        Subtype.coe_lt_coe.mpr (Set.mem_Ioo.mp p.2.2).2⟩⟩
  left_inv := by
    rintro ⟨w, hw⟩
    apply Subtype.ext; dsimp only
    have hray : DiscreteCone.rayOfRadiusPos
        (DiscreteCone.base (DiscreteCone.rayOfRadiusPos w hw.1))
        (by simp) = DiscreteCone.rayOfRadiusPos w hw.1 := by
      simp [DiscreteCone.base_def]
    rw [hray]
    exact DiscreteCone.mk_rayOfRadiusPos w hw.1
  right_inv := by
    rintro ⟨⟨b, hb⟩, ⟨t, ht⟩⟩
    rw [DiscreteCone.baseSet_def] at hb
    rcases hb with ⟨a, rfl⟩
    apply Prod.ext
    · apply Subtype.ext; dsimp only
      have hray : DiscreteCone.rayOfRadiusPos (DiscreteCone.base a) (by simp) = a := by
        simp [DiscreteCone.base_def]
      have hray2 : DiscreteCone.rayOfRadiusPos
          (DiscreteCone.mk (DiscreteCone.rayOfRadiusPos (DiscreteCone.base a) (by simp)) t)
          (by rw [DiscreteCone.radius_mk]; exact Subtype.coe_lt_coe.mpr (Set.mem_Ioo.mp ht).1) =
          a := by
        rw [DiscreteCone.rayOfRadiusPos_mk, hray]
      rw [hray2]
    · apply Subtype.ext; simp
  continuous_toFun := by
    refine Continuous.prodMk ?_
      ((DiscreteCone.radius.continuous.comp continuous_subtype_val).subtype_mk _)
    rw [continuous_def]
    intro S _
    have hpre : (fun w : {w : DiscreteCone Λ |
        0 < (DiscreteCone.radius w : ℝ) ∧ (DiscreteCone.radius w : ℝ) < 1} ↦
        (⟨DiscreteCone.base (DiscreteCone.rayOfRadiusPos w.1 w.2.1),
          base_mem_baseSet _⟩ : DiscreteCone.baseSet Λ)) ⁻¹' S =
        Subtype.val ⁻¹'
          (⋃ (a : Λ) (_ : (⟨DiscreteCone.base a, base_mem_baseSet a⟩ :
              DiscreteCone.baseSet Λ) ∈ S),
            DiscreteCone.raySet a) := by
      ext ⟨w, hw⟩
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hS
        refine ⟨DiscreteCone.rayOfRadiusPos w hw.1, hS, ?_⟩
        rw [DiscreteCone.raySet_def]
        exact ⟨DiscreteCone.radius w, hw.1, (DiscreteCone.mk_rayOfRadiusPos w hw.1).symm⟩
      · rintro ⟨a, haS, hray⟩
        rw [DiscreteCone.raySet_def] at hray
        rcases hray with ⟨t, _, rfl⟩
        rw [DiscreteCone.rayOfRadiusPos_mk a t hw.1]
        exact haS
    rw [hpre]
    exact (isOpen_iUnion fun a ↦ isOpen_iUnion fun _ ↦ DiscreteCone.isOpen_raySet a).preimage
      continuous_subtype_val
  continuous_invFun := by
    let _ : TopologicalSpace Λ := ⊥
    have : DiscreteTopology Λ := ⟨rfl⟩
    have hmk : Continuous (fun q : Λ × I ↦ DiscreteCone.mk q.1 q.2) :=
      DiscreteCone.isQuotientMap_mk.continuous
    have hbase : Continuous (fun b : DiscreteCone.baseSet Λ ↦
        DiscreteCone.rayOfRadiusPos b.1 (by rw [DiscreteCone.mem_baseSet_iff.mp b.2]; norm_num)) :=
      let _ := discreteTopology_baseSet Λ
      continuous_of_discreteTopology
    exact (hmk.comp ((hbase.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- Flag decomposition: when `K` is flag and `W_v ⊆ {radius < 1}`, the open slice
`{z : Z | z.1 v ∈ W_v}` splits as a product of `W_v`, the discrete base coordinates outside
`{v} ∪ N(v)`, and the induced polyhedral product on the link `N(v)`. -/
private noncomputable def flagSliceHomeomorph {ι : Type u} {Λ : ι → Type v}
    {K : AbstractSimplicialComplex ι} (hK : K.IsFlag) (v : ι)
    (W_v : Set (DiscreteCone (Λ v)))
    (hW_v : ∀ w ∈ W_v, (DiscreteCone.radius w : ℝ) < 1) :
    {z : polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal | z.1 v ∈ W_v} ≃ₜ
      W_v ×
      (∀ i : {i : ι | i ≠ v ∧ ¬ K.oneSkeleton.Adj v i}, DiscreteCone.baseSet (Λ i.1)) ×
      polyhedralProduct
        (fun i : {i : ι | K.oneSkeleton.Adj v i} ↦ DiscreteCone.baseSet (Λ i.1))
        (K.restrict {i : ι | K.oneSkeleton.Adj v i}).faceIdeal := by
  classical
  let Z := polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal
  let N : Set ι := {i : ι | K.oneSkeleton.Adj v i}
  let Rest : Set ι := {i : ι | i ≠ v ∧ ¬ K.oneSkeleton.Adj v i}
  let Z_N := polyhedralProduct (fun i : N ↦ DiscreteCone.baseSet (Λ i.1)) (K.restrict N).faceIdeal
  have hRest_mem : ∀ (z : {z : Z | z.1 v ∈ W_v}) (i : Rest),
      z.1.1 i.1 ∈ DiscreteCone.baseSet (Λ i.1) := by
    intro z i
    by_contra hnotB
    have hv_notB : z.1.1 v ∉ DiscreteCone.baseSet (Λ v) := by
      rw [DiscreteCone.mem_baseSet_iff]
      intro h1
      have := hW_v _ z.2
      rw [h1] at this
      exact lt_irrefl _ this
    have hpair : ({v, i.1} : Finset ι) ∈ K := by
      refine (AbstractSimplicialComplex.mem_faceIdeal_iff.mp
        (mem_polyhedralProduct_iff.mp z.1.2)) (Finset.insert_nonempty _ _) ?_
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hv_notB
      · exact hnotB
    have hadj : K.oneSkeleton.Adj v i.1 :=
      AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨i.2.1.symm, hpair⟩
    exact i.2.2 hadj
  let invVal : W_v × (∀ i : Rest, DiscreteCone.baseSet (Λ i.1)) × Z_N →
      (∀ i : ι, DiscreteCone (Λ i)) := fun p i ↦
    if hiv : i = v then hiv ▸ p.1.1
    else if hN : i ∈ N then p.2.2.1 ⟨i, hN⟩
    else (p.2.1 ⟨i, hiv, hN⟩).1
  have hinv_mem_Z : ∀ p : W_v × (∀ i : Rest, DiscreteCone.baseSet (Λ i.1)) × Z_N,
      invVal p ∈ polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal := by
    intro p
    rw [mem_polyhedralProduct_iff, AbstractSimplicialComplex.mem_faceIdeal_iff]
    intro f hf hf_sub
    refine AbstractSimplicialComplex.isFlag_iff.mp hK hf fun τ hτf hτcard ↦ ?_
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hτcard
    have ha_supp : invVal p a ∉ DiscreteCone.baseSet (Λ a) :=
      hf_sub (hτf (Finset.mem_insert_self a {b}))
    have hb_supp : invVal p b ∉ DiscreteCone.baseSet (Λ b) :=
      hf_sub (hτf (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
    have hnotRest : ∀ x, invVal p x ∉ DiscreteCone.baseSet (Λ x) → x = v ∨ x ∈ N := by
      intro x hx
      by_contra h
      push Not at h
      have hval : invVal p x = (p.2.1 ⟨x, h.1, h.2⟩).1 := by
        simp [invVal, h.1, h.2]
      exact hx (hval ▸ (p.2.1 ⟨x, h.1, h.2⟩).2)
    rcases hnotRest a ha_supp with rfl | haN
    · rcases hnotRest b hb_supp with rfl | hbN
      · exact (hab rfl).elim
      · exact (AbstractSimplicialComplex.oneSkeleton_adj.mp hbN).2
    · rcases hnotRest b hb_supp with rfl | hbN
      · have hpair : ({b, a} : Finset ι) ∈ K :=
          (AbstractSimplicialComplex.oneSkeleton_adj.mp haN).2
        rwa [Finset.pair_comm]
      · have hsubN : (({⟨a, haN⟩, ⟨b, hbN⟩} : Finset N) : Set N) ⊆
            polyhedralSupport (fun i : N ↦ DiscreteCone.baseSet (Λ i.1)) p.2.2.1 := by
          intro x hx
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl
          · have hax : invVal p a = p.2.2.1 ⟨a, haN⟩ := by
              have hne : a ≠ v := (K.oneSkeleton.ne_of_adj haN).symm
              simp [invVal, hne, haN]
            simpa [hax] using ha_supp
          · have hbx : invVal p b = p.2.2.1 ⟨b, hbN⟩ := by
              have hne : b ≠ v := (K.oneSkeleton.ne_of_adj hbN).symm
              simp [invVal, hne, hbN]
            simpa [hbx] using hb_supp
        have hmemN : ({⟨a, haN⟩, ⟨b, hbN⟩} : Finset N) ∈ K.restrict N :=
          (AbstractSimplicialComplex.mem_faceIdeal_iff.mp
            (mem_polyhedralProduct_iff.mp p.2.2.2)) (Finset.insert_nonempty _ _) hsubN
        simpa [AbstractSimplicialComplex.mem_restrict_iff] using hmemN
  have hinv_v : ∀ p, invVal p v = p.1.1 := fun p ↦ by simp [invVal]
  refine
    { toFun := fun z ↦
        (⟨z.1.1 v, z.2⟩, fun i ↦ ⟨z.1.1 i.1, hRest_mem z i⟩, restrictProj K N z.1)
      invFun := fun p ↦ ⟨⟨invVal p, hinv_mem_Z p⟩, by
        change invVal p v ∈ W_v
        rw [hinv_v]; exact p.1.2⟩
      left_inv := by
        intro z
        apply Subtype.ext; apply Subtype.ext; ext i
        by_cases hiv : i = v
        · subst hiv; simp [invVal]
        · by_cases hN : i ∈ N
          · simp [invVal, hiv, hN, restrictProj]
          · simp [invVal, hiv, hN]
      right_inv := by
        rintro ⟨w, b, y⟩
        refine Prod.ext (Subtype.ext (hinv_v _)) (Prod.ext ?_ ?_)
        · funext ⟨i, hne, hnotN⟩
          apply Subtype.ext
          have hnotN' : i ∉ N := hnotN
          simp [invVal, hne, hnotN']
        · apply Subtype.ext; funext ⟨i, hi⟩
          have hne : i ≠ v := (K.oneSkeleton.ne_of_adj hi).symm
          simp [invVal, hne, restrictProj]
      continuous_toFun := by
        refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
        · exact ((continuous_apply v).comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
        · refine continuous_pi fun i ↦ ?_
          exact ((continuous_apply i.1).comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
        · exact (restrictProj K N).continuous.comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _) _
        by_cases hiv : i = v
        · subst hiv
          have hfun : (fun p : W_v × (∀ j : Rest, DiscreteCone.baseSet (Λ j.1)) × Z_N ↦
              invVal p i) = fun p ↦ p.1.1 := by
            ext p; simp [invVal]
          rw [hfun]
          exact continuous_subtype_val.comp continuous_fst
        · by_cases hN : i ∈ N
          · have hfun : (fun p : W_v × (∀ j : Rest, DiscreteCone.baseSet (Λ j.1)) × Z_N ↦
                invVal p i) = fun p ↦ p.2.2.1 ⟨i, hN⟩ := by
              ext p; simp [invVal, hiv, hN]
            rw [hfun]
            exact (continuous_apply (⟨i, hN⟩ : N)).comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
          · have hfun : (fun p : W_v × (∀ j : Rest, DiscreteCone.baseSet (Λ j.1)) × Z_N ↦
                invVal p i) = fun p ↦ (p.2.1 ⟨i, hiv, hN⟩).1 := by
              ext p; simp [invVal, hiv, hN]
            rw [hfun]
            exact continuous_subtype_val.comp
              ((continuous_apply (⟨i, hiv, hN⟩ : Rest)).comp (continuous_fst.comp continuous_snd)) }

/-- Both `U` and `U ∩ V` in the Mayer–Vietoris open cover satisfy the higher-homotopy and
`π₁`-injectivity hypotheses whenever the link polyhedral product is aspherical. -/
private lemma flagSlice_homotopy_props {ι : Type u} {Λ : ι → Type v}
    {K : AbstractSimplicialComplex ι} (hK : K.IsFlag) (v : ι)
    (W_v : Set (DiscreteCone (Λ v)))
    (hW_v : ∀ w ∈ W_v, (DiscreteCone.radius w : ℝ) < 1)
    (hW_π : ∀ (k : ℕ) (w : W_v), Subsingleton (π_ (k + 1) W_v w))
    (hZ_N : ∀ y : polyhedralProduct
        (fun i : {i : ι | K.oneSkeleton.Adj v i} ↦ DiscreteCone.baseSet (Λ i.1))
        (K.restrict {i : ι | K.oneSkeleton.Adj v i}).faceIdeal,
      TauCeti.IsAspherical _ y) :
    let Z := polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal
    let S : Set Z := {z : Z | z.1 v ∈ W_v}
    (∀ (u : S) (n : ℕ), Subsingleton (π_ (n + 2) S u)) ∧
    (∀ u : S, Function.Injective
      (HomotopyGroup.map (N := Fin 1) ⟨Subtype.val, continuous_subtype_val⟩ rfl :
        π_ 1 S u → π_ 1 Z u.1)) := by
  intro Z S
  let N : Set ι := {i : ι | K.oneSkeleton.Adj v i}
  let Rest : Set ι := {i : ι | i ≠ v ∧ ¬ K.oneSkeleton.Adj v i}
  let BRest := ∀ i : Rest, DiscreteCone.baseSet (Λ i.1)
  let Z_N := polyhedralProduct (fun i : N ↦ DiscreteCone.baseSet (Λ i.1)) (K.restrict N).faceIdeal
  have _ : ∀ i : Rest, DiscreteTopology (DiscreteCone.baseSet (Λ i.1)) :=
    fun i ↦ discreteTopology_baseSet (Λ i.1)
  have _ : TotallyDisconnectedSpace BRest := Pi.totallyDisconnectedSpace
  let e := flagSliceHomeomorph hK v W_v hW_v
  constructor
  · intro u n
    have _ : Subsingleton (π_ (n + 2) W_v (e u).1) := hW_π (n + 1) (e u).1
    have _ : Subsingleton (π_ (n + 2) BRest (e u).2.1) :=
      HomotopyGroup.subsingleton_of_totallyDisconnectedSpace
    have _ : Subsingleton (π_ (n + 2) _ (e u).2.2) :=
      (hZ_N (e u).2.2).subsingleton_homotopyGroup n
    have hEq := (HomotopyGroup.homeomorphEquiv (N := Fin (n + 2)) e u).trans
      ((HomotopyGroup.prodEquiv (e u).1 (e u).2).trans
        (Equiv.prodCongr (Equiv.refl _) (HomotopyGroup.prodEquiv (e u).2.1 (e u).2.2)))
    exact hEq.subsingleton
  · intro u
    let incl : C(S, Z) := ⟨Subtype.val, continuous_subtype_val⟩
    let rN := restrictProj (Λ := Λ) K N
    let eC : C(S, W_v × BRest × Z_N) := ⟨e, e.continuous⟩
    let p₁ : C(W_v × BRest × Z_N, BRest × Z_N) := ContinuousMap.snd
    let p₂ : C(BRest × Z_N, Z_N) := ContinuousMap.snd
    have hcomp : p₂.comp (p₁.comp eC) = rN.comp incl := by
      ext z i
      rfl
    have heC : eC u = e u := rfl
    have hp₁ : p₁ (e u) = (e u).2 := rfl
    have hp₂ : p₂ (e u).2 = (e u).2.2 := rfl
    have hrN : (rN.comp incl) u = rN u.1 := rfl
    have h1 : Function.Injective (HomotopyGroup.map (N := Fin 1) eC heC) := by
      have hfun : HomotopyGroup.map (N := Fin 1) eC heC =
          HomotopyGroup.homeomorphEquiv e u :=
        funext fun a ↦ (HomotopyGroup.homeomorphEquiv_apply e u a).symm
      rw [hfun]
      exact (HomotopyGroup.homeomorphEquiv (N := Fin 1) e u).injective
    have _ : Subsingleton (π_ 1 W_v (e u).1) := hW_π 0 (e u).1
    have _ : Subsingleton (π_ 1 BRest (e u).2.1) :=
      HomotopyGroup.subsingleton_of_totallyDisconnectedSpace
    have h2 : Function.Injective (HomotopyGroup.map (N := Fin 1) p₁ hp₁) :=
      injective_map_snd_of_subsingleton (x := (e u).1) (y := (e u).2)
    have h3 : Function.Injective (HomotopyGroup.map (N := Fin 1) p₂ hp₂) :=
      injective_map_snd_of_subsingleton (x := (e u).2.1) (y := (e u).2.2)
    have h_inj_all : Function.Injective
        (HomotopyGroup.map (N := Fin 1) (rN.comp incl) hrN) := by
      have hmap_eq :
          HomotopyGroup.map (N := Fin 1) p₂ hp₂ ∘
          (HomotopyGroup.map (N := Fin 1) p₁ hp₁ ∘
           HomotopyGroup.map (N := Fin 1) eC heC) =
          HomotopyGroup.map (N := Fin 1) (rN.comp incl) hrN := by
        rw [HomotopyGroup.map_comp_map (N := Fin 1) p₁ hp₁ eC heC,
          HomotopyGroup.map_comp_map_of_comp_eq hcomp hp₂ _ hrN]
        rfl
      rw [← hmap_eq]
      exact h3.comp (h2.comp h1)
    rw [← HomotopyGroup.map_comp_map (N := Fin 1) rN rfl incl rfl] at h_inj_all
    exact Function.Injective.of_comp h_inj_all

/-- Homotopy properties of the open set `V = {z : Z | 0 < radius (z.1 v)}`: `V` deformation
retracts onto `baseSet (Λ v) × Z_M` compatibly with the coordinate projection `r_M : Z → Z_M`. -/
private lemma posRadiusSlice_homotopy_props {ι : Type u} {Λ : ι → Type v}
    (K : AbstractSimplicialComplex ι) (v : ι)
    (hZ_M : ∀ y : polyhedralProduct
        (fun i : {i : ι | i ≠ v} ↦ DiscreteCone.baseSet (Λ i.1))
        (K.restrict {i : ι | i ≠ v}).faceIdeal,
      TauCeti.IsAspherical _ y) :
    let Z := polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal
    let V : Set Z := {z : Z | 0 < (DiscreteCone.radius (z.1 v) : ℝ)}
    (∀ (u : V) (n : ℕ), Subsingleton (π_ (n + 2) V u)) ∧
    (∀ u : V, Function.Injective
      (HomotopyGroup.map (N := Fin 1) ⟨Subtype.val, continuous_subtype_val⟩ rfl :
        π_ 1 V u → π_ 1 Z u.1)) := by
  classical
  intro Z V
  let M : Set ι := {i : ι | i ≠ v}
  let Z_M := polyhedralProduct (fun i : M ↦ DiscreteCone.baseSet (Λ i.1)) (K.restrict M).faceIdeal
  let V₀ := DiscreteCone.baseSet (Λ v) × Z_M
  let rM := restrictProj (Λ := Λ) K M
  have _ : DiscreteTopology (DiscreteCone.baseSet (Λ v)) := discreteTopology_baseSet (Λ v)
  have hray_cont : Continuous (fun z : V ↦
      (⟨DiscreteCone.base (DiscreteCone.rayOfRadiusPos (z.1.1 v) z.2),
        base_mem_baseSet _⟩ : DiscreteCone.baseSet (Λ v))) := by
    rw [continuous_def]
    intro S _
    have hpre : (fun z : V ↦
        (⟨DiscreteCone.base (DiscreteCone.rayOfRadiusPos (z.1.1 v) z.2),
          base_mem_baseSet _⟩ : DiscreteCone.baseSet (Λ v))) ⁻¹' S =
        (fun z : V ↦ z.1.1 v) ⁻¹'
          (⋃ (a : Λ v) (_ : (⟨DiscreteCone.base a, base_mem_baseSet a⟩ :
              DiscreteCone.baseSet (Λ v)) ∈ S),
            DiscreteCone.raySet a) := by
      ext ⟨z, hz⟩
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hS
        refine ⟨DiscreteCone.rayOfRadiusPos (z.1 v) hz, hS, ?_⟩
        rw [DiscreteCone.raySet_def]
        exact ⟨DiscreteCone.radius (z.1 v), hz, (DiscreteCone.mk_rayOfRadiusPos (z.1 v) hz).symm⟩
      · rintro ⟨a, haS, hray⟩
        rw [DiscreteCone.raySet_def] at hray
        rcases hray with ⟨t, _, hmk⟩
        have hray_eq : DiscreteCone.rayOfRadiusPos (z.1 v) hz = a := by simp [hmk]
        simpa [hray_eq] using haS
    rw [hpre]
    exact (isOpen_iUnion fun a ↦ isOpen_iUnion fun _ ↦ DiscreteCone.isOpen_raySet a).preimage
      ((continuous_apply v).comp (continuous_subtype_val.comp continuous_subtype_val))
  let ρ : C(V, V₀) :=
    ⟨fun z ↦ (⟨DiscreteCone.base (DiscreteCone.rayOfRadiusPos (z.1.1 v) z.2),
        base_mem_baseSet _⟩, rM z.1),
     hray_cont.prodMk (rM.continuous.comp continuous_subtype_val)⟩
  let insVal : V₀ → (∀ i : ι, DiscreteCone (Λ i)) := fun p i ↦
    if hi : i = v then hi ▸ p.1.1 else p.2.1 ⟨i, hi⟩
  have hins_mem_Z : ∀ p : V₀, insVal p ∈ Z := by
    intro p
    rw [mem_polyhedralProduct_iff, AbstractSimplicialComplex.mem_faceIdeal_iff]
    intro f hf hf_sub
    have hv_not_mem : v ∉ f := by
      intro hvf
      have hv_supp := hf_sub hvf
      simp only [mem_polyhedralSupport_iff, insVal, dite_true] at hv_supp
      exact hv_supp p.1.2
    let fM : Finset M := f.attach.map
      ⟨fun (x : {a // a ∈ f}) ↦ (⟨x.1, fun h ↦ hv_not_mem (h ▸ x.2)⟩ : M),
       fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : M → ι) h)⟩
    have hfM_img : fM.image Subtype.val = f := by
      ext i
      simp only [Finset.mem_image, fM, Finset.mem_map, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩; exact ha
      · intro hi; exact ⟨⟨i, fun h ↦ hv_not_mem (h ▸ hi)⟩, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
    have hfM_ne : fM.Nonempty := by
      obtain ⟨x, hx⟩ := hf
      exact ⟨⟨x, fun h ↦ hv_not_mem (h ▸ hx)⟩,
        Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩
    have hfM_sub : (fM : Set M) ⊆
        polyhedralSupport (fun i : M ↦ DiscreteCone.baseSet (Λ i.1)) p.2.1 := by
      intro x hx
      simp only [Finset.mem_coe, fM, Finset.mem_map, Finset.mem_attach, true_and] at hx
      rcases hx with ⟨⟨y, hyf⟩, hxy⟩
      have hyx : y = x.1 := congrArg Subtype.val hxy
      have hsupp := hf_sub (hyx ▸ hyf)
      have hne : x.1 ≠ v := x.2
      simp only [mem_polyhedralSupport_iff, insVal, hne, dite_false] at hsupp ⊢
      exact hsupp
    have hmemM : fM ∈ K.restrict M :=
      (AbstractSimplicialComplex.mem_faceIdeal_iff.mp
        (mem_polyhedralProduct_iff.mp p.2.2)) hfM_ne hfM_sub
    rw [← hfM_img]
    exact (AbstractSimplicialComplex.mem_restrict_iff K M fM).mp hmemM
  have hins_mem_V : ∀ p : V₀, (⟨insVal p, hins_mem_Z p⟩ : Z) ∈ V := by
    intro p
    change 0 < (DiscreteCone.radius (insVal p v) : ℝ)
    simp only [insVal, dite_true]
    rw [DiscreteCone.mem_baseSet_iff.mp p.1.2]
    norm_num
  have hins_cont : Continuous insVal := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = v
    · subst hi
      have hfun : (fun p : V₀ ↦ insVal p i) = fun p ↦ p.1.1 := by
        ext p; simp [insVal]
      rw [hfun]
      exact continuous_subtype_val.comp continuous_fst
    · have hfun : (fun p : V₀ ↦ insVal p i) = fun p ↦ p.2.1 ⟨i, hi⟩ := by
        ext p; simp [insVal, hi]
      rw [hfun]
      exact (continuous_apply (⟨i, hi⟩ : M)).comp (continuous_subtype_val.comp continuous_snd)
  let ι₀ : C(V₀, V) :=
    ⟨fun p ↦ ⟨⟨insVal p, hins_mem_Z p⟩, hins_mem_V p⟩,
     (hins_cont.subtype_mk _).subtype_mk _⟩
  have hρ_ι₀ : ρ.comp ι₀ = ContinuousMap.id V₀ := by
    refine ContinuousMap.ext fun ⟨⟨b, hb⟩, y⟩ ↦ Prod.ext ?_ ?_
    · apply Subtype.ext
      rw [DiscreteCone.baseSet_def] at hb
      rcases hb with ⟨a, rfl⟩
      have hray : DiscreteCone.rayOfRadiusPos (DiscreteCone.base a) (by simp) = a := by
        simp [DiscreteCone.base_def]
      simp [ρ, ι₀, insVal, hray]
    · apply Subtype.ext; funext ⟨j, hj⟩
      have hne : j ≠ v := hj
      simp [ρ, ι₀, rM, restrictProj, insVal, hne]
  have hrad_mem_I : ∀ (s : I) (z : V),
      (1 - (s : ℝ)) + (s : ℝ) * (DiscreteCone.radius (z.1.1 v) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro s z
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
    have hr0 : 0 ≤ (DiscreteCone.radius (z.1.1 v) : ℝ) := (DiscreteCone.radius (z.1.1 v)).2.1
    have hr1 : (DiscreteCone.radius (z.1.1 v) : ℝ) ≤ 1 := (DiscreteCone.radius (z.1.1 v)).2.2
    constructor
    · positivity
    · nlinarith
  have hrad_pos : ∀ (s : I) (z : V),
      0 < (1 - (s : ℝ)) + (s : ℝ) * (DiscreteCone.radius (z.1.1 v) : ℝ) := by
    intro s z
    by_cases hs1 : (s : ℝ) = 1
    · have hz : 0 < (DiscreteCone.radius (z.1.1 v) : ℝ) := z.2
      rw [hs1]; linarith
    · have hlt : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 hs1
      have h1 : 0 < 1 - (s : ℝ) := sub_pos.mpr hlt
      have h2 : 0 ≤ (s : ℝ) * (DiscreteCone.radius (z.1.1 v) : ℝ) :=
        mul_nonneg s.2.1 (DiscreteCone.radius (z.1.1 v)).2.1
      linarith
  let hVal : I × V → ∀ i : ι, DiscreteCone (Λ i) := fun p i ↦
    if hi : i = v then
      hi ▸ DiscreteCone.mk (DiscreteCone.rayOfRadiusPos (p.2.1.1 v) p.2.2)
        ⟨(1 - (p.1 : ℝ)) + (p.1 : ℝ) * (DiscreteCone.radius (p.2.1.1 v) : ℝ),
          hrad_mem_I p.1 p.2⟩
    else p.2.1.1 i
  have hVal_mem_Z : ∀ p : I × V, hVal p ∈ Z := by
    intro p
    rw [mem_polyhedralProduct_iff]
    apply K.faceIdeal.lower _ (mem_polyhedralProduct_iff.mp p.2.1.2)
    intro i hi
    simp only [mem_polyhedralSupport_iff] at hi ⊢
    intro hzB
    apply hi
    by_cases hiv : i = v
    · subst hiv
      simp only [hVal, dite_true, DiscreteCone.mem_baseSet_iff] at hzB ⊢
      apply Subtype.ext
      simp [hzB]
    · simpa only [hVal, hiv, dite_false] using hzB
  have hVal_mem_V : ∀ p : I × V, (⟨hVal p, hVal_mem_Z p⟩ : Z) ∈ V := by
    intro p
    change 0 < (DiscreteCone.radius (hVal p v) : ℝ)
    simp only [hVal, dite_true, DiscreteCone.radius_mk]
    exact hrad_pos p.1 p.2
  have hVal_cont : Continuous hVal := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = v
    · subst hi
      have hfun : (fun p : I × V ↦ hVal p i) = fun p ↦
          DiscreteCone.mk (DiscreteCone.rayOfRadiusPos (p.2.1.1 i) p.2.2)
            ⟨(1 - (p.1 : ℝ)) + (p.1 : ℝ) * (DiscreteCone.radius (p.2.1.1 i) : ℝ),
              hrad_mem_I p.1 p.2⟩ := by
        ext p; simp [hVal]
      rw [hfun]
      let _ : TopologicalSpace (Λ i) := ⊥
      have : DiscreteTopology (Λ i) := ⟨rfl⟩
      have hmk : Continuous (fun q : Λ i × I ↦ DiscreteCone.mk q.1 q.2) :=
        DiscreteCone.isQuotientMap_mk.continuous
      have hray : Continuous (fun z : V ↦ DiscreteCone.rayOfRadiusPos (z.1.1 i) z.2) := by
        rw [continuous_def]
        intro S _
        have hpre : (fun z : V ↦ DiscreteCone.rayOfRadiusPos (z.1.1 i) z.2) ⁻¹' S =
            (fun z : V ↦ z.1.1 i) ⁻¹' (⋃ a ∈ S, DiscreteCone.raySet a) := by
          ext ⟨z, hz⟩
          simp only [Set.mem_preimage, Set.mem_iUnion]
          constructor
          · intro hS
            refine ⟨DiscreteCone.rayOfRadiusPos (z.1 i) hz, hS, ?_⟩
            rw [DiscreteCone.raySet_def]
            exact ⟨DiscreteCone.radius (z.1 i), hz,
              (DiscreteCone.mk_rayOfRadiusPos (z.1 i) hz).symm⟩
          · rintro ⟨a, haS, hray⟩
            rw [DiscreteCone.raySet_def] at hray
            rcases hray with ⟨t, _, hmk⟩
            have hray_eq : DiscreteCone.rayOfRadiusPos (z.1 i) hz = a := by simp [hmk]
            simpa [hray_eq] using haS
        rw [hpre]
        exact (isOpen_biUnion fun a _ ↦ DiscreteCone.isOpen_raySet a).preimage
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val))
      have hrad : Continuous (fun p : I × V ↦
          (⟨(1 - (p.1 : ℝ)) + (p.1 : ℝ) * (DiscreteCone.radius (p.2.1.1 i) : ℝ),
            hrad_mem_I p.1 p.2⟩ : I)) :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp
              (DiscreteCone.radius.continuous.comp
                ((continuous_apply i).comp
                  (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))))))
          |>.subtype_mk _
      exact hmk.comp ((hray.comp continuous_snd).prodMk hrad)
    · have hfun : (fun p : I × V ↦ hVal p i) = fun p ↦ p.2.1.1 i := by
        ext p; simp [hVal, hi]
      rw [hfun]
      exact (continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  let H : (ι₀.comp ρ).Homotopy (ContinuousMap.id V) :=
    { toFun := fun p ↦ ⟨⟨hVal p, hVal_mem_Z p⟩, hVal_mem_V p⟩
      continuous_toFun := (hVal_cont.subtype_mk _).subtype_mk _
      map_zero_left := fun z ↦ by
        apply Subtype.ext; apply Subtype.ext; ext i
        by_cases hi : i = v
        · subst hi
          simp [hVal, ι₀, ρ, insVal, DiscreteCone.base_def]
        · simp [hVal, ι₀, ρ, insVal, rM, restrictProj, hi]
      map_one_left := fun z ↦ by
        apply Subtype.ext; apply Subtype.ext; ext i
        by_cases hi : i = v
        · subst hi
          simp only [hVal, dite_true, ContinuousMap.id_apply]
          have h1 : (⟨(1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) * (DiscreteCone.radius (z.1.1 i) : ℝ),
              hrad_mem_I 1 z⟩ : I) = DiscreteCone.radius (z.1.1 i) := by
            apply Subtype.ext; simp
          rw [h1]
          exact DiscreteCone.mk_rayOfRadiusPos (z.1.1 i) z.2
        · simp [hVal, hi] }
  let eV : ContinuousMap.HomotopyEquiv V V₀ :=
    { toFun := ρ
      invFun := ι₀
      left_inv := ⟨H⟩
      right_inv := ⟨hρ_ι₀ ▸ ContinuousMap.Homotopy.refl _⟩ }
  constructor
  · intro u n
    have _ : Subsingleton (π_ (n + 2) (DiscreteCone.baseSet (Λ v)) (ρ u).1) :=
      HomotopyGroup.subsingleton_of_totallyDisconnectedSpace
    have _ : Subsingleton (π_ (n + 2) Z_M (ρ u).2) :=
      (hZ_M (ρ u).2).subsingleton_homotopyGroup n
    have hEq := (HomotopyGroup.equivOfHomotopyEquiv (N := Fin (n + 2)) eV u).trans
      (HomotopyGroup.prodEquiv (ρ u).1 (ρ u).2)
    exact hEq.subsingleton
  · intro u
    let incl : C(V, Z) := ⟨Subtype.val, continuous_subtype_val⟩
    let pSnd : C(V₀, Z_M) := ContinuousMap.snd
    have hcomp : pSnd.comp eV.toFun = rM.comp incl := by
      ext z i
      rfl
    have _ : Subsingleton (π_ 1 (DiscreteCone.baseSet (Λ v)) (eV.toFun u).1) :=
      HomotopyGroup.subsingleton_of_totallyDisconnectedSpace
    have h1 : Function.Injective (HomotopyGroup.map (N := Fin 1) eV.toFun rfl :
        π_ 1 V u → π_ 1 V₀ (eV.toFun u)) :=
      (HomotopyGroup.map_bijective_of_homotopyEquiv (N := Fin 1) eV u).1
    have h2 : Function.Injective
        (HomotopyGroup.map (N := Fin 1) pSnd (rfl : pSnd (eV.toFun u) = (eV.toFun u).2)) :=
      injective_map_snd_of_subsingleton (x := (eV.toFun u).1) (y := (eV.toFun u).2)
    have h_inj_all : Function.Injective
        (HomotopyGroup.map (N := Fin 1) (rM.comp incl) (rfl : (rM.comp incl) u = rM u.1)) := by
      have hmap_eq :
          HomotopyGroup.map (N := Fin 1) pSnd (rfl : pSnd (eV.toFun u) = (eV.toFun u).2) ∘
          HomotopyGroup.map (N := Fin 1) eV.toFun (rfl : eV.toFun u = eV.toFun u) =
          HomotopyGroup.map (N := Fin 1) (rM.comp incl) (rfl : (rM.comp incl) u = rM u.1) :=
        HomotopyGroup.map_comp_map_of_comp_eq hcomp _ _ _
      rw [← hmap_eq]
      exact h2.comp h1
    rw [← HomotopyGroup.map_comp_map (N := Fin 1) rM rfl incl rfl] at h_inj_all
    exact Function.Injective.of_comp h_inj_all

/-- In universe `Type 0`, the polyhedral product `(DiscreteCone Λ, baseSet Λ)^K` of a flag
simplicial complex on a finite vertex set is aspherical at every basepoint. -/
theorem isAspherical_polyhedralProduct_discreteCone_of_isFlag_type0
    {ι : Type} [Finite ι] {Λ : ι → Type} [∀ i, Nonempty (Λ i)]
    {K : AbstractSimplicialComplex ι} (hK : K.IsFlag)
    (z₀ : polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal) :
    TauCeti.IsAspherical
      (polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal) z₀ := by
  suffices h : ∀ (n : ℕ) {ι : Type} [Finite ι], Nat.card ι = n →
      ∀ {Λ : ι → Type} [∀ i, Nonempty (Λ i)] {K : AbstractSimplicialComplex ι},
      K.IsFlag →
      ∀ z₀ : polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal,
      TauCeti.IsAspherical
        (polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal) z₀ from
    h (Nat.card ι) rfl hK z₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι hFin hcard Λ hΛ K hK z₀
    let Z := polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal
    have hPC : PathConnectedSpace Z :=
      pathConnectedSpace_polyhedralProduct
        (fun i ↦ ⟨DiscreteCone.base (Classical.arbitrary (Λ i)), base_mem_baseSet _⟩) K
    by_cases hEmpty : IsEmpty ι
    · have _ : Subsingleton Z := ⟨fun x y ↦ Subtype.ext (funext fun i ↦ hEmpty.elim i)⟩
      exact TauCeti.IsAspherical.mk hPC fun m ↦ HomotopyGroup.subsingleton_of_subsingleton
    · rw [not_isEmpty_iff] at hEmpty
      obtain ⟨v⟩ := hEmpty
      have _ : LocallyPathConnectedSpace Z :=
        locallyPathConnectedSpace_polyhedralProduct_discreteCone K
      have _ : TauCeti.SemilocallySimplyConnectedSpace Z :=
        semilocallySimplyConnectedSpace_polyhedralProduct_discreteCone K
      let N : Set ι := {i : ι | K.oneSkeleton.Adj v i}
      let M : Set ι := {i : ι | i ≠ v}
      let _ : Fintype ι := Fintype.ofFinite ι
      have hcard_lt : ∀ (S : Set ι), v ∉ S → Nat.card S < n := by
        intro S hvS
        classical
        rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt hvS
      have hZ_N : ∀ y : polyhedralProduct
          (fun i : N ↦ DiscreteCone.baseSet (Λ i.1)) (K.restrict N).faceIdeal,
          TauCeti.IsAspherical _ y :=
        ih (Nat.card N) (hcard_lt N (K.oneSkeleton.loopless.irrefl v)) rfl (isFlag_restrict hK N)
      have hZ_M : ∀ y : polyhedralProduct
          (fun i : M ↦ DiscreteCone.baseSet (Λ i.1)) (K.restrict M).faceIdeal,
          TauCeti.IsAspherical _ y :=
        ih (Nat.card M) (hcard_lt M (by simp [M])) rfl (isFlag_restrict hK M)
      let W_U : Set (DiscreteCone (Λ v)) := {w | (DiscreteCone.radius w : ℝ) < 1}
      let W_UV : Set (DiscreteCone (Λ v)) :=
        {w | 0 < (DiscreteCone.radius w : ℝ) ∧ (DiscreteCone.radius w : ℝ) < 1}
      let U : Set Z := {z : Z | z.1 v ∈ W_U}
      let V : Set Z := {z : Z | 0 < (DiscreteCone.radius (z.1 v) : ℝ)}
      have hU_open : IsOpen U :=
        DiscreteCone.isOpen_radius_lt_one.preimage
          ((continuous_apply v).comp continuous_subtype_val)
      have hV_open : IsOpen V :=
        isOpen_lt continuous_const
          (continuous_subtype_val.comp
            (DiscreteCone.radius.continuous.comp
              ((continuous_apply v).comp continuous_subtype_val)))
      have hUV_univ : U ∪ V = Set.univ := by
        ext z
        simp only [Set.mem_union, Set.mem_univ, iff_true, U, V, W_U, Set.mem_ofPred_eq]
        rcases eq_or_lt_of_le (DiscreteCone.radius (z.1 v)).2.1 with h0 | hpos
        · exact Or.inl (by linarith)
        · exact Or.inr hpos
      have hU_props := flagSlice_homotopy_props hK v W_U (fun _ hw ↦ hw)
        (fun k w ↦ by
          have _ : ContractibleSpace W_U := DiscreteCone.contractibleSpace_radius_lt_one
          exact HomotopyGroup.subsingleton_of_contractibleSpace)
        hZ_N
      have hUV_props := flagSlice_homotopy_props hK v W_UV (fun _ hw ↦ hw.2)
        (fun k w ↦ by
          let e := radiusIooHomeomorph (Λ v)
          have _ : DiscreteTopology (DiscreteCone.baseSet (Λ v)) :=
            discreteTopology_baseSet (Λ v)
          have _ : Subsingleton (π_ (k + 1) (DiscreteCone.baseSet (Λ v)) (e w).1) :=
            HomotopyGroup.subsingleton_of_totallyDisconnectedSpace
          have _ : ContractibleSpace (Set.Ioo (0 : I) 1) := contractibleSpace_Ioo_unitInterval
          have _ : Subsingleton (π_ (k + 1) (Set.Ioo (0 : I) 1) (e w).2) :=
            HomotopyGroup.subsingleton_of_contractibleSpace
          exact ((HomotopyGroup.homeomorphEquiv (N := Fin (k + 1)) e w).trans
            (HomotopyGroup.prodEquiv (e w).1 (e w).2)).subsingleton)
        hZ_N
      have hV_props := posRadiusSlice_homotopy_props (Λ := Λ) K v hZ_M
      have hUV_eq : ({z : Z | z.1 v ∈ W_UV} : Set Z) = U ∩ V := by
        ext z; simp [U, V, W_U, W_UV, and_comm]
      dsimp only at hUV_props
      rw [hUV_eq] at hUV_props
      exact PaperLib.AlgebraicTopology.isAspherical_of_isOpen_union
        hU_open hV_open hUV_univ
        hU_props.1 hV_props.1 hUV_props.1
        hU_props.2 hV_props.2 hUV_props.2 z₀

/-! ### 4. Universe-polymorphic upgrade via compact support -/

/-- Pullback of an abstract simplicial complex along a vertex bijection. -/
private def comapEquiv {ι : Type u} {κ : Type v} (K : AbstractSimplicialComplex ι)
    (e : κ ≃ ι) : AbstractSimplicialComplex κ where
  faces := {s : Finset κ | s.map e.toEmbedding ∈ K}
  isRelLowerSet_faces := fun {_} hs ↦
    ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces hs).1,
     fun _ hts htne ↦ (K.isRelLowerSet_faces hs).2 (Finset.map_subset_map.mpr hts) htne.map⟩
  singleton_mem := fun j ↦ by
    change ({j} : Finset κ).map e.toEmbedding ∈ K
    rw [Finset.map_singleton]
    exact K.singleton_mem (e j)

private lemma isFlag_comapEquiv {ι : Type u} {κ : Type v} {K : AbstractSimplicialComplex ι}
    (hK : K.IsFlag) (e : κ ≃ ι) : (comapEquiv K e).IsFlag := by
  rw [AbstractSimplicialComplex.isFlag_iff]
  intro f hf h2
  change f.map e.toEmbedding ∈ K
  refine AbstractSimplicialComplex.isFlag_iff.mp hK hf.map fun τ hτf hτcard ↦ ?_
  let τ' : Finset κ := τ.map e.symm.toEmbedding
  have hτ'_sub : τ' ⊆ f := by
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨i, hiτ, rfl⟩
    rcases Finset.mem_map.mp (hτf hiτ) with ⟨j', hj'f, hij'⟩
    simpa [← hij'] using hj'f
  have hτ'_card : τ'.card = 2 := by simpa [τ'] using hτcard
  have hmem : τ'.map e.toEmbedding ∈ K := h2 hτ'_sub hτ'_card
  have hEq : τ'.map e.toEmbedding = τ := by
    ext i
    simp [τ']
  rwa [hEq] at hmem

/-- Reindexing homeomorphism on polyhedral products for a constant target factor. -/
private def polyhedralProductReindex {ι : Type u} {κ : Type v} {X : Type*}
    [TopologicalSpace X] {B : Set X} (K : AbstractSimplicialComplex ι) (e : κ ≃ ι) :
    polyhedralProduct (fun _ : κ ↦ B) (comapEquiv K e).faceIdeal ≃ₜ
      polyhedralProduct (fun _ : ι ↦ B) K.faceIdeal where
  toFun z := ⟨fun i ↦ z.1 (e.symm i), by
    rw [mem_polyhedralProduct_iff, AbstractSimplicialComplex.mem_faceIdeal_iff]
    intro f hf hf_sub
    let f' : Finset κ := f.map e.symm.toEmbedding
    have hmem : f' ∈ comapEquiv K e := by
      refine (AbstractSimplicialComplex.mem_faceIdeal_iff.mp
        (mem_polyhedralProduct_iff.mp z.2)) hf.map ?_
      intro j hj
      rcases Finset.mem_map.mp hj with ⟨i, hif, rfl⟩
      exact hf_sub hif
    have hEq : f'.map e.toEmbedding = f := by ext i; simp [f']
    have hmem' : f'.map e.toEmbedding ∈ K := hmem
    rwa [hEq] at hmem'⟩
  invFun z := ⟨fun j ↦ z.1 (e j), by
    rw [mem_polyhedralProduct_iff, AbstractSimplicialComplex.mem_faceIdeal_iff]
    intro f hf hf_sub
    change f.map e.toEmbedding ∈ K
    refine (AbstractSimplicialComplex.mem_faceIdeal_iff.mp
      (mem_polyhedralProduct_iff.mp z.2)) hf.map ?_
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨j, hjf, rfl⟩
    exact hf_sub hjf⟩
  left_inv z := by apply Subtype.ext; ext j; simp
  right_inv z := by apply Subtype.ext; ext i; simp
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_pi fun i ↦
        (continuous_apply (e.symm i) : Continuous fun f : κ → X ↦ f (e.symm i)).comp
          continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk
      (continuous_pi fun j ↦
        (continuous_apply (e j) : Continuous fun f : ι → X ↦ f (e j)).comp
          continuous_subtype_val) _

/-- For any finite vertex type `ι : Type u`, any family of nonempty ray sets `Λ : ι → Type v`,
and any flag abstract simplicial complex `K` on `ι`, the polyhedral product
`(DiscreteCone Λ, baseSet Λ)^K` is aspherical at every basepoint. -/
theorem isAspherical_polyhedralProduct_discreteCone_of_isFlag
    {ι : Type u} [Finite ι] {Λ : ι → Type v} [∀ i, Nonempty (Λ i)]
    {K : AbstractSimplicialComplex ι} (hK : K.IsFlag)
    (z₀ : polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal) :
    TauCeti.IsAspherical
      (polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal) z₀ := by
  classical
  let Z := polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal
  have hPC : PathConnectedSpace Z :=
    pathConnectedSpace_polyhedralProduct
      (fun i ↦ ⟨DiscreteCone.base (Classical.arbitrary (Λ i)), base_mem_baseSet _⟩) K
  refine TauCeti.IsAspherical.mk hPC fun n ↦ ?_
  suffices hall : ∀ a : π_ (n + 2) Z z₀,
      a = ⟦(GenLoop.const : GenLoop (Fin (n + 2)) Z z₀)⟧ from
    ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
  intro a
  refine Quotient.inductionOn' a fun p ↦ ?_
  let _ : Fintype ι := Fintype.ofFinite ι
  have hS_fin : ∀ i : ι,
      {a : Λ i | ∃ r : I, 0 < (r : ℝ) ∧
        DiscreteCone.mk a r ∈ Set.range (fun t : Fin (n + 2) → I ↦ (p t).1 i)}.Finite := by
    intro i
    have hcomp : IsCompact (Set.range (fun t : Fin (n + 2) → I ↦ (p t).1 i)) :=
      isCompact_range ((continuous_apply i).comp (continuous_subtype_val.comp p.1.continuous))
    exact DiscreteCone.finite_rays_of_isCompact hcomp
  let F : ∀ i : ι, Finset (Λ i) := fun i ↦ (hS_fin i).toFinset ∪ {Classical.arbitrary (Λ i)}
  let N : ℕ := 1 + Finset.univ.sup (fun i : ι ↦ (F i).card)
  have hN_pos : 0 < N := Nat.add_pos_left Nat.one_pos _
  have _ : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  have hcard_le : ∀ i : ι, (F i).card ≤ N := fun i ↦
    le_trans (Finset.le_sup (f := fun i : ι ↦ (F i).card) (Finset.mem_univ i)) (Nat.le_add_left _ _)
  let eF : ∀ i : ι, Fin (F i).card ≃ ↥(F i) := fun i ↦
    (Fintype.equivFinOfCardEq (Fintype.card_coe (F i))).symm
  let φ : ∀ i : ι, Fin N → Λ i := fun i k ↦
    if hk : k.1 < (F i).card then (eF i ⟨k.1, hk⟩).1 else Classical.arbitrary (Λ i)
  let ψ : ∀ i : ι, Λ i → Fin N := fun i a ↦
    if ha : a ∈ F i then
      ⟨((eF i).symm ⟨a, ha⟩).1, lt_of_lt_of_le ((eF i).symm ⟨a, ha⟩).2 (hcard_le i)⟩
    else ⟨0, hN_pos⟩
  have hφψ : ∀ (i : ι) (a : Λ i), a ∈ F i → φ i (ψ i a) = a := by
    intro i a ha
    have hlt : ((eF i).symm ⟨a, ha⟩).1 < (F i).card := ((eF i).symm ⟨a, ha⟩).2
    simp only [ψ, ha, dite_true, φ, hlt, Fin.eta, Equiv.apply_symm_apply]
  let Z_mid := polyhedralProduct (fun _ : ι ↦ DiscreteCone.baseSet (Fin N)) K.faceIdeal
  let Φ_mid : C(Z_mid, Z) :=
    polyhedralProductMap K.faceIdeal (fun i ↦ DiscreteCone.map (φ i))
      (fun i ↦ DiscreteCone.mapsTo_baseSet (φ i))
  let Ψ_mid : C(Z, Z_mid) :=
    polyhedralProductMap K.faceIdeal (fun i ↦ DiscreteCone.map (ψ i))
      (fun i ↦ DiscreteCone.mapsTo_baseSet (ψ i))
  obtain ⟨m, ⟨e_ι'⟩⟩ := Finite.exists_equiv_fin ι
  let e_ι : Fin m ≃ ι := e_ι'.symm
  let K' : AbstractSimplicialComplex (Fin m) := comapEquiv K e_ι
  let Z' := polyhedralProduct (fun _ : Fin m ↦ DiscreteCone.baseSet (Fin N)) K'.faceIdeal
  let reidx : Z' ≃ₜ Z_mid := polyhedralProductReindex K e_ι
  let Φ : C(Z', Z) := Φ_mid.comp ⟨reidx, reidx.continuous⟩
  let Ψ : C(Z, Z') := (⟨reidx.symm, reidx.symm.continuous⟩ : C(Z_mid, Z')).comp Ψ_mid
  have hΦΨ_pt : ∀ t : Fin (n + 2) → I, Φ (Ψ (p t)) = p t := by
    intro t
    apply Subtype.ext; ext i
    have hlhs : (Φ (Ψ (p t))).1 i =
        DiscreteCone.map (φ i) (DiscreteCone.map (ψ i) ((p t).1 i)) := by
      simp only [Φ, Ψ, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        Homeomorph.apply_symm_apply, Φ_mid, Ψ_mid]
      rfl
    rw [hlhs]
    by_cases h0 : (DiscreteCone.radius ((p t).1 i) : ℝ) = 0
    · have hapex : (p t).1 i = DiscreteCone.apex :=
        DiscreteCone.eq_apex_iff.mpr (Subtype.ext h0)
      rw [hapex, DiscreteCone.map_apex, DiscreteCone.map_apex]
    · have hpos : 0 < (DiscreteCone.radius ((p t).1 i) : ℝ) :=
        lt_of_le_of_ne (DiscreteCone.radius ((p t).1 i)).2.1 (Ne.symm h0)
      let a := DiscreteCone.rayOfRadiusPos ((p t).1 i) hpos
      let r := DiscreteCone.radius ((p t).1 i)
      have hmk : DiscreteCone.mk a r = (p t).1 i :=
        DiscreteCone.mk_rayOfRadiusPos ((p t).1 i) hpos
      have haF : a ∈ F i := by
        apply Finset.mem_union_left
        rw [Set.Finite.mem_toFinset]
        exact ⟨r, hpos, t, hmk.symm⟩
      rw [← hmk, DiscreteCone.map_mk, DiscreteCone.map_mk, hφψ i a haF]
  have h0_bdy : (0 : Fin (n + 2) → I) ∈ Cube.boundary (Fin (n + 2)) :=
    ⟨0, Or.inl rfl⟩
  have hΦΨ_z₀ : Φ (Ψ z₀) = z₀ := by
    have hp0 : p 0 = z₀ := p.2 0 h0_bdy
    simpa [hp0] using hΦΨ_pt 0
  have hp_eq : GenLoop.map Φ hΦΨ_z₀ (GenLoop.map Ψ rfl p) = p := by
    refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
    change (GenLoop.map Φ hΦΨ_z₀ (GenLoop.map Ψ rfl p)) t = p t
    rw [GenLoop.map_apply, GenLoop.map_apply]
    exact hΦΨ_pt t
  have hZ'_asph : TauCeti.IsAspherical Z' (Ψ z₀) :=
    isAspherical_polyhedralProduct_discreteCone_of_isFlag_type0 (isFlag_comapEquiv hK e_ι) (Ψ z₀)
  have hsub : Subsingleton (π_ (n + 2) Z' (Ψ z₀)) := hZ'_asph.subsingleton_homotopyGroup n
  have hloop_eq : (⟦GenLoop.map Ψ rfl p⟧ : π_ (n + 2) Z' (Ψ z₀)) =
      (⟦GenLoop.const⟧ : π_ (n + 2) Z' (Ψ z₀)) :=
    hsub.elim _ _
  change (⟦p⟧ : π_ (n + 2) Z z₀) = (⟦GenLoop.const⟧ : π_ (n + 2) Z z₀)
  rw [← hp_eq, ← HomotopyGroup.map_mk Φ hΦΨ_z₀, hloop_eq, HomotopyGroup.map_mk, GenLoop.map_const]

end TopologicalSpace

end PaperLib
