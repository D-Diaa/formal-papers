module

public import PaperLib.AlgebraicTopology.Homotopy.SimpleSpace.FreeHomotopy
public import TauCeti.Topology.Circle.Loop

import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Free Homotopy Loop Classes and Fundamental-Group Conjugacy

This module establishes the topological identification of free homotopy loop classes with
fundamental-group conjugacy classes under standard Lean axioms (`namespace TopologicalSpace`):

1. **Free-homotopy loop map**: `TopologicalSpace.freeHomotopyLoopMap :
   ConjClasses (FundamentalGroup X x₀) → ContinuousMap.FreeHomotopySet Circle X` sending a
   conjugacy class of based loops at $x_0$ to its free circle homotopy class via `Path.toCircle`.
2. **Injectivity, surjectivity, and conjugacy equivalence**:
   - `TopologicalSpace.injective_freeHomotopyLoopMap` on arbitrary topological spaces;
   - `TopologicalSpace.surjective_freeHomotopyLoopMap` and the canonical equivalence
     `TopologicalSpace.freeHomotopyLoopEquiv` on path-connected spaces;
   - basepoint-change invariance along paths
     (`TopologicalSpace.freeHomotopyLoopMap_comp_fundamentalGroupMulEquivOfPath`) and covariant
     naturality under continuous maps (`TopologicalSpace.freeHomotopyLoopMap_naturality`).

## Main declarations

* `TopologicalSpace.freeHomotopyLoopMap`, `TopologicalSpace.freeHomotopyLoopMap_mk_fromPath`,
  `TopologicalSpace.freeHomotopyLoopMap_one`
* `TopologicalSpace.injective_freeHomotopyLoopMap`,
  `TopologicalSpace.surjective_freeHomotopyLoopMap`, `TopologicalSpace.freeHomotopyLoopEquiv`
* `TopologicalSpace.freeHomotopyLoopMap_comp_fundamentalGroupMulEquivOfPath`,
  `TopologicalSpace.freeHomotopyLoopMap_naturality`
-/

public section

noncomputable section

open scoped ContinuousMap Topology unitInterval

namespace TopologicalSpace

section FreeLoopHelpers

variable {X : Type*} [TopologicalSpace X]

private lemma isQuotientMap_id_prod_unitToCircle :
    Topology.IsQuotientMap (Prod.map (id : I → I) TauCeti.unitToCircle) :=
  (continuous_id.prodMap TauCeti.unitToCircle.continuous).isClosedMap.isQuotientMap
    (continuous_id.prodMap TauCeti.unitToCircle.continuous)
    (Function.surjective_id.prodMap TauCeti.unitToCircle_surjective)

private def liftPeriodicHomotopy (H : C(I × I, X)) (h01 : ∀ s : I, H (s, 0) = H (s, 1)) :
    C(I × Circle, X) := by
  let q : I × I → I × Circle := Prod.map id TauCeti.unitToCircle
  have hsurj : Function.Surjective q :=
    Function.surjective_id.prodMap TauCeti.unitToCircle_surjective
  let g : I × Circle → X := fun y ↦ H (Function.surjInv hsurj y)
  have hgq : g ∘ q = H := by
    funext ⟨s, t⟩; dsimp only [Function.comp_apply, g]
    have hinv : q (Function.surjInv hsurj (q (s, t))) = q (s, t) :=
      Function.surjInv_eq hsurj (q (s, t))
    rcases hst : Function.surjInv hsurj (q (s, t)) with ⟨s', t'⟩
    rw [hst] at hinv
    have hs : s' = s := congrArg Prod.fst hinv
    have ht : TauCeti.unitToCircle t' = TauCeti.unitToCircle t := congrArg Prod.snd hinv
    subst hs
    rcases TauCeti.eq_or_of_unitToCircle_eq ht with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact h01 s'
    · exact (h01 s').symm
  exact ⟨g, isQuotientMap_id_prod_unitToCircle.continuous_iff.mpr (hgq ▸ H.continuous)⟩

private lemma liftPeriodicHomotopy_unitToCircle (H : C(I × I, X))
    (h01 : ∀ s : I, H (s, 0) = H (s, 1)) (s t : I) :
    liftPeriodicHomotopy H h01 (s, TauCeti.unitToCircle t) = H (s, t) := by
  let q : I × I → I × Circle := Prod.map id TauCeti.unitToCircle
  have hsurj : Function.Surjective q :=
    Function.surjective_id.prodMap TauCeti.unitToCircle_surjective
  change H (Function.surjInv hsurj (q (s, t))) = H (s, t)
  have hinv : q (Function.surjInv hsurj (q (s, t))) = q (s, t) :=
    Function.surjInv_eq hsurj (q (s, t))
  rcases hst : Function.surjInv hsurj (q (s, t)) with ⟨s', t'⟩
  rw [hst] at hinv
  have hs : s' = s := congrArg Prod.fst hinv
  have ht : TauCeti.unitToCircle t' = TauCeti.unitToCircle t := congrArg Prod.snd hinv
  subst hs
  rcases TauCeti.eq_or_of_unitToCircle_eq ht with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact h01 s'
  · exact (h01 s').symm

private lemma homotopic_toCircle_of_loop_family {x₀ x₁ : X} {γ₀ : Path x₀ x₀} {γ₁ : Path x₁ x₁}
    (H : C(I × I, X)) (h01 : ∀ s : I, H (s, 0) = H (s, 1))
    (h0 : ∀ t : I, H (0, t) = γ₀ t) (h1 : ∀ t : I, H (1, t) = γ₁ t) :
    γ₀.toCircle.Homotopic γ₁.toCircle :=
  ⟨{ toContinuousMap := liftPeriodicHomotopy H h01
     map_zero_left := fun z ↦ by
       obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
       exact (liftPeriodicHomotopy_unitToCircle H h01 0 t).trans
         ((h0 t).trans (γ₀.toCircle_unitToCircle t).symm)
     map_one_left := fun z ↦ by
       obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
       exact (liftPeriodicHomotopy_unitToCircle H h01 1 t).trans
         ((h1 t).trans (γ₁.toCircle_unitToCircle t).symm) }⟩

private lemma homotopic_toCircle_of_path_homotopic {x₀ : X} {γ₀ γ₁ : Path x₀ x₀}
    (h : γ₀.Homotopic γ₁) : γ₀.toCircle.Homotopic γ₁.toCircle := by
  obtain ⟨K⟩ := h
  refine homotopic_toCircle_of_loop_family K.toContinuousMap
    (fun s ↦ ((K.prop s 0 (Or.inl rfl)).trans γ₀.source).trans
      ((K.prop s 1 (Or.inr rfl)).trans γ₀.target).symm)
    (fun t ↦ K.apply_zero t) (fun t ↦ K.apply_one t)

private lemma continuous_family_trans {a b c : I → X}
    (α : ∀ s : I, Path (a s) (b s)) (β : ∀ s : I, Path (b s) (c s))
    (hα : Continuous fun st : I × I ↦ α st.1 st.2)
    (hβ : Continuous fun st : I × I ↦ β st.1 st.2) :
    Continuous fun st : I × I ↦ ((α st.1).trans (β st.1)) st.2 := by
  let j1 : I × I → I × I := fun st ↦
    (st.1, ⟨min 1 (2 * (st.2 : ℝ)), le_min zero_le_one (mul_nonneg zero_le_two st.2.2.1),
      min_le_left _ _⟩)
  let j2 : I × I → I × I := fun st ↦
    (st.1, ⟨max 0 (2 * (st.2 : ℝ) - 1), le_max_left _ _,
      max_le zero_le_one (by linarith [st.2.2.2])⟩)
  have hj1 : Continuous j1 := by fun_prop
  have hj2 : Continuous j2 := by fun_prop
  have heq : (fun st : I × I ↦ ((α st.1).trans (β st.1)) st.2) =
      fun st : I × I ↦ if (st.2 : ℝ) ≤ 1 / 2 then (fun p ↦ α p.1 p.2) (j1 st)
        else (fun p ↦ β p.1 p.2) (j2 st) := by
    funext ⟨s, t⟩; rw [Path.trans_apply]; split_ifs with ht
    · exact congrArg (α s) (Subtype.ext (min_eq_right (by linarith)).symm)
    · exact congrArg (β s) (Subtype.ext (max_eq_right (by linarith)).symm)
  rw [heq]
  refine continuous_if_le (continuous_subtype_val.comp continuous_snd) continuous_const
    (hα.comp hj1).continuousOn (hβ.comp hj2).continuousOn fun st hst ↦ ?_
  have h1 : (j1 st).2 = 1 := Subtype.ext (by simp [j1, hst])
  have h2 : (j2 st).2 = 0 := Subtype.ext (by simp [j2, hst])
  dsimp only
  rw [show (j1 st).1 = st.1 from rfl, show (j2 st).1 = st.1 from rfl, h1, h2,
    (α st.1).target, (β st.1).source]

private lemma path_conj_eval_congr {a₀ a₁ x₁ : X} (α : Path a₀ x₁) (α' : Path a₁ x₁)
    (γ : Path x₁ x₁) (hα : ∀ t : I, α t = α' t) (t : I) :
    (α.trans (γ.trans α.symm)) t = (α'.trans (γ.trans α'.symm)) t := by
  simp only [Path.trans_apply, Path.symm_apply]
  split_ifs
  · exact hα _
  · rfl
  · exact hα _

private lemma homotopic_toCircle_path_conj {x₀ x₁ : X} (p : Path x₀ x₁) (γ : Path x₁ x₁) :
    (p.trans (γ.trans p.symm)).toCircle.Homotopic γ.toCircle := by
  let u : I × I → I := fun st ↦
    ⟨(1 - (st.2 : ℝ)) * (st.1 : ℝ) + (st.2 : ℝ),
      by nlinarith [st.2.2.1, st.2.2.2, st.1.2.1],
      by nlinarith [st.2.2.1, st.2.2.2, st.1.2.2]⟩
  have hu_cont : Continuous u := by fun_prop
  let q : ∀ s : I, Path (p s) x₁ := fun s ↦
    { toFun := fun t ↦ p (u (s, t))
      continuous_toFun := p.continuous.comp (hu_cont.comp (continuous_const.prodMk continuous_id))
      source' := congrArg p (Subtype.ext (by simp [u]))
      target' := (congrArg p (Subtype.ext (by simp [u]))).trans p.target }
  have hq_cont : Continuous fun st : I × I ↦ q st.1 st.2 := p.continuous.comp hu_cont
  have hq_symm_cont : Continuous fun st : I × I ↦ (q st.1).symm st.2 := by
    change Continuous fun st : I × I ↦ q st.1 (unitInterval.symm st.2)
    exact hq_cont.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
  have hloop_cont : Continuous fun st : I × I ↦ ((q st.1).trans (γ.trans (q st.1).symm)) st.2 :=
    continuous_family_trans q (fun s ↦ γ.trans (q s).symm) hq_cont
      (continuous_family_trans (fun _ ↦ γ) (fun s ↦ (q s).symm)
        (γ.continuous.comp continuous_snd) hq_symm_cont)
  have hq0 : ∀ t : I, q 0 t = p t := fun t ↦ congrArg p (Subtype.ext (by simp [u]))
  have hq1 : ∀ t : I, q 1 t = Path.refl x₁ t := fun t ↦
    (congrArg p (Subtype.ext (by dsimp [u]; ring))).trans p.target
  let γ_top : Path x₁ x₁ := (Path.refl x₁).trans (γ.trans (Path.refl x₁))
  have h1 : (p.trans (γ.trans p.symm)).toCircle.Homotopic γ_top.toCircle :=
    homotopic_toCircle_of_loop_family ⟨_, hloop_cont⟩
      (fun s ↦ (((q s).trans (γ.trans (q s).symm)).source).trans
        (((q s).trans (γ.trans (q s).symm)).target).symm)
      (fun t ↦ path_conj_eval_congr (q 0) p γ hq0 t)
      (fun t ↦ by
        change ((q 1).trans (γ.trans (q 1).symm)) t =
          ((Path.refl x₁).trans (γ.trans (Path.refl x₁).symm)) t
        exact path_conj_eval_congr (q 1) (Path.refl x₁) γ hq1 t)
  exact h1.trans (homotopic_toCircle_of_path_homotopic
    ((Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl γ)))

end FreeLoopHelpers

section FreeHomotopyConj

variable (X : Type*) [TopologicalSpace X] (x₀ : X)

private def basedLoopToFreeCircle :
    FundamentalGroup X x₀ → ContinuousMap.FreeHomotopySet Circle X :=
  fun g ↦ Quotient.liftOn g.toPath
    (fun γ : Path x₀ x₀ ↦ ContinuousMap.FreeHomotopySet.mk γ.toCircle)
    fun _ _ h ↦ ContinuousMap.FreeHomotopySet.mk_eq_mk_iff.mpr
      (homotopic_toCircle_of_path_homotopic h)

private lemma basedLoopToFreeCircle_fromPath_mk (γ : Path x₀ x₀) :
    basedLoopToFreeCircle X x₀ (FundamentalGroup.fromPath (.mk γ)) =
      ContinuousMap.FreeHomotopySet.mk γ.toCircle := rfl

private lemma basedLoopToFreeCircle_isConj {g₁ g₂ : FundamentalGroup X x₀} (h : IsConj g₁ g₂) :
    basedLoopToFreeCircle X x₀ g₁ = basedLoopToFreeCircle X x₀ g₂ := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  obtain ⟨qc⟩ := c; obtain ⟨q₁⟩ := g₁
  obtain ⟨pc, rfl⟩ := Path.Homotopic.Quotient.mk_surjective qc
  obtain ⟨p₁, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q₁
  have hmul : (CategoryTheory.End.of (Path.Homotopic.Quotient.mk pc) : FundamentalGroup X x₀) *
      CategoryTheory.End.of (Path.Homotopic.Quotient.mk p₁) *
      (CategoryTheory.End.of (Path.Homotopic.Quotient.mk pc))⁻¹ =
      FundamentalGroup.fromPath (.mk (pc.symm.trans (p₁.trans pc))) := by
    simp only [FundamentalGroup.mul_def, FundamentalGroup.inv_def,
      ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  rw [hmul]
  change basedLoopToFreeCircle X x₀ (FundamentalGroup.fromPath (.mk p₁)) =
    basedLoopToFreeCircle X x₀ (FundamentalGroup.fromPath (.mk (pc.symm.trans (p₁.trans pc))))
  rw [basedLoopToFreeCircle_fromPath_mk, basedLoopToFreeCircle_fromPath_mk,
    ContinuousMap.FreeHomotopySet.mk_eq_mk_iff]
  have hconj := (homotopic_toCircle_path_conj pc.symm p₁).symm
  rwa [Path.symm_symm] at hconj

/-- Canonical map `ConjClasses (FundamentalGroup X x₀) → [Circle, X]` sending the conjugacy class
of a based loop at $x_0$ to its free homotopy class in `ContinuousMap.FreeHomotopySet Circle X`. -/
def freeHomotopyLoopMap :
    ConjClasses (FundamentalGroup X x₀) → ContinuousMap.FreeHomotopySet Circle X :=
  Quotient.lift (basedLoopToFreeCircle X x₀) fun _ _ h ↦ basedLoopToFreeCircle_isConj X x₀ h

/-- Evaluation of `freeHomotopyLoopMap` on the conjugacy class of a based loop `γ : Path x₀ x₀`. -/
@[simp, grind =]
theorem freeHomotopyLoopMap_mk_fromPath (γ : Path x₀ x₀) :
    freeHomotopyLoopMap X x₀ (ConjClasses.mk (FundamentalGroup.fromPath (.mk γ))) =
      ContinuousMap.FreeHomotopySet.mk γ.toCircle := by rfl

/-- `freeHomotopyLoopMap` sends the trivial conjugacy class `1` to the constant loop at $x_0$. -/
@[simp, grind =]
theorem freeHomotopyLoopMap_one :
    freeHomotopyLoopMap X x₀ 1 =
      ContinuousMap.FreeHomotopySet.mk (ContinuousMap.const Circle x₀) := by
  have h1 : (1 : ConjClasses (FundamentalGroup X x₀)) =
      ConjClasses.mk (FundamentalGroup.fromPath (.mk (Path.refl x₀))) := rfl
  rw [h1, freeHomotopyLoopMap_mk_fromPath]
  congr 1; ext z; obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z; simp

variable {X x₀}

/-- **Injectivity of `freeHomotopyLoopMap`**: on any topological space $X$ and basepoint
$x_0 \in X$, two based loops at $x_0$ are freely homotopic as maps `Circle → X` if and only if
they are conjugate in `FundamentalGroup X x₀`. -/
theorem injective_freeHomotopyLoopMap :
    Function.Injective (freeHomotopyLoopMap X x₀) := by
  intro c₁ c₂ heq
  obtain ⟨g₁, rfl⟩ := ConjClasses.mk_surjective c₁
  obtain ⟨g₂, rfl⟩ := ConjClasses.mk_surjective c₂
  obtain ⟨q₁⟩ := g₁; obtain ⟨q₂⟩ := g₂
  obtain ⟨γ₁, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q₁
  obtain ⟨γ₂, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q₂
  change freeHomotopyLoopMap X x₀ (ConjClasses.mk (FundamentalGroup.fromPath (.mk γ₁))) =
    freeHomotopyLoopMap X x₀ (ConjClasses.mk (FundamentalGroup.fromPath (.mk γ₂))) at heq
  rw [freeHomotopyLoopMap_mk_fromPath, freeHomotopyLoopMap_mk_fromPath,
    ContinuousMap.FreeHomotopySet.mk_eq_mk_iff] at heq
  obtain ⟨H⟩ := heq
  let K : (γ₁ : C(I, X)).Homotopy (γ₂ : C(I, X)) :=
    { toFun := fun st ↦ H (st.1, TauCeti.unitToCircle st.2)
      continuous_toFun := H.continuous.comp
        (continuous_fst.prodMk (TauCeti.unitToCircle.continuous.comp continuous_snd))
      map_zero_left := fun t ↦ (H.apply_zero _).trans (γ₁.toCircle_unitToCircle t)
      map_one_left := fun t ↦ (H.apply_one _).trans (γ₂.toCircle_unitToCircle t) }
  have hK := Path.Homotopic.map_trans_evalAt K Path.id
  let c : Path x₀ x₀ :=
    { toFun := fun s ↦ H (s, 1)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := (H.apply_zero 1).trans γ₁.toCircle_one
      target' := (H.apply_one 1).trans γ₂.toCircle_one }
  have hc0 : (K.evalAt 0).cast γ₁.source.symm γ₂.source.symm = c := by
    ext s; change H (s, TauCeti.unitToCircle 0) = H (s, 1); simp
  have hc1 : (K.evalAt 1).cast γ₁.target.symm γ₂.target.symm = c := by
    ext s; change H (s, TauCeti.unitToCircle 1) = H (s, 1); simp
  have hKcast := hK.pathCast γ₁.source.symm γ₂.target.symm
  have hγ₁ : (Path.id.map γ₁.continuous).cast γ₁.source.symm γ₁.target.symm = γ₁ := by ext; rfl
  have hγ₂ : (Path.id.map γ₂.continuous).cast γ₂.source.symm γ₂.target.symm = γ₂ := by ext; rfl
  rw [Path.cast_trans (Path.id.map γ₁.continuous) (K.evalAt 1)
    γ₁.source.symm γ₁.target.symm γ₂.target.symm,
    Path.cast_trans (K.evalAt 0) (Path.id.map γ₂.continuous)
    γ₁.source.symm γ₂.source.symm γ₂.target.symm,
    hγ₁, hγ₂, hc0, hc1] at hKcast
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  refine ⟨FundamentalGroup.fromPath (.mk c), ?_⟩
  change FundamentalGroup.fromPath (.mk c) * FundamentalGroup.fromPath (.mk γ₁) *
      (FundamentalGroup.fromPath (.mk c))⁻¹ = FundamentalGroup.fromPath (.mk γ₂)
  rw [mul_inv_eq_iff_eq_mul]
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁ |>.trans (.mk c)) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c |>.trans (.mk γ₂))
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  exact congrArg FundamentalGroup.fromPath (Quotient.sound hKcast)

/-- **Surjectivity of `freeHomotopyLoopMap`** on a path-connected topological space $X$. -/
theorem surjective_freeHomotopyLoopMap [PathConnectedSpace X] :
    Function.Surjective (freeHomotopyLoopMap X x₀) := by
  intro q
  induction q using ContinuousMap.FreeHomotopySet.ind with
  | h f =>
    let x₁ : X := f 1
    let γ₁ : Path x₁ x₁ :=
      { toContinuousMap := f.comp TauCeti.unitToCircle
        source' := by change f (TauCeti.unitToCircle 0) = f 1; simp
        target' := by change f (TauCeti.unitToCircle 1) = f 1; simp }
    have hγ₁_eq : γ₁.toCircle = f := by
      ext z; obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
      exact γ₁.toCircle_unitToCircle t
    let p : Path x₀ x₁ := PathConnectedSpace.somePath x₀ x₁
    refine ⟨ConjClasses.mk (FundamentalGroup.fromPath (.mk (p.trans (γ₁.trans p.symm)))), ?_⟩
    rw [freeHomotopyLoopMap_mk_fromPath, ContinuousMap.FreeHomotopySet.mk_eq_mk_iff, ← hγ₁_eq]
    exact homotopic_toCircle_path_conj p γ₁

variable (X x₀)

/-- **Free-Homotopy Conjugacy Equivalence**: on any path-connected topological space $X$ with
basepoint $x_0 \in X$, `ConjClasses (FundamentalGroup X x₀) ≃ [Circle, X]`. -/
def freeHomotopyLoopEquiv [PathConnectedSpace X] :
    ConjClasses (FundamentalGroup X x₀) ≃ ContinuousMap.FreeHomotopySet Circle X :=
  Equiv.ofBijective (freeHomotopyLoopMap X x₀)
    ⟨injective_freeHomotopyLoopMap, surjective_freeHomotopyLoopMap⟩

/-- Definitional unfolding of `TopologicalSpace.freeHomotopyLoopEquiv`. -/
theorem freeHomotopyLoopEquiv_def [PathConnectedSpace X] :
    freeHomotopyLoopEquiv X x₀ =
      Equiv.ofBijective (freeHomotopyLoopMap X x₀)
        ⟨injective_freeHomotopyLoopMap, surjective_freeHomotopyLoopMap⟩ := by rfl

/-- Pointwise evaluation of `TopologicalSpace.freeHomotopyLoopEquiv`. -/
@[simp, grind =]
theorem freeHomotopyLoopEquiv_apply [PathConnectedSpace X]
    (c : ConjClasses (FundamentalGroup X x₀)) :
    freeHomotopyLoopEquiv X x₀ c = freeHomotopyLoopMap X x₀ c := by rfl

variable {X x₀}

/-- Basepoint-change naturality: transporting conjugacy classes along any path
$p : x_0 \leadsto x_1$ commutes with `freeHomotopyLoopMap`. -/
theorem freeHomotopyLoopMap_comp_fundamentalGroupMulEquivOfPath {x₁ : X} (p : Path x₀ x₁)
    (c : ConjClasses (FundamentalGroup X x₀)) :
    freeHomotopyLoopMap X x₁
        (ConjClasses.map (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom c) =
      freeHomotopyLoopMap X x₀ c := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c; obtain ⟨q⟩ := g
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  change freeHomotopyLoopMap X x₁
      (ConjClasses.mk (FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.fromPath (.mk γ)))) =
    freeHomotopyLoopMap X x₀ (ConjClasses.mk (FundamentalGroup.fromPath (.mk γ)))
  have hp_eq : FundamentalGroup.fundamentalGroupMulEquivOfPath p
      (FundamentalGroup.fromPath (.mk γ)) =
      FundamentalGroup.fromPath (.mk (p.symm.trans (γ.trans p))) := by
    ext
    simp only [FundamentalGroup.fundamentalGroupMulEquivOfPath, CategoryTheory.Iso.conj_apply_asHom,
      CategoryTheory.Groupoid.isoEquivHom_symm_apply_inv,
      CategoryTheory.Groupoid.isoEquivHom_symm_apply_hom, FundamentalGroupoid.comp_eq,
      Path.Homotopic.Quotient.mk''_eq_mk, ← Path.Homotopic.Quotient.mk_trans]
    change (Path.Homotopic.Quotient.mk p).symm.trans (Path.Homotopic.Quotient.mk (γ.trans p)) = _
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  rw [hp_eq, freeHomotopyLoopMap_mk_fromPath, freeHomotopyLoopMap_mk_fromPath,
    ContinuousMap.FreeHomotopySet.mk_eq_mk_iff]
  have hconj := homotopic_toCircle_path_conj p.symm γ
  rwa [Path.symm_symm] at hconj

/-- Covariant functoriality of `freeHomotopyLoopMap` under continuous maps $F : C(X, Y)$. -/
theorem freeHomotopyLoopMap_naturality {Y : Type*} [TopologicalSpace Y] (F : C(X, Y))
    (c : ConjClasses (FundamentalGroup X x₀)) :
    freeHomotopyLoopMap Y (F x₀) (ConjClasses.map (FundamentalGroup.map F x₀) c) =
      ContinuousMap.FreeHomotopySet.mapRight F (freeHomotopyLoopMap X x₀ c) := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c; obtain ⟨q⟩ := g
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  change freeHomotopyLoopMap Y (F x₀)
      (ConjClasses.mk (FundamentalGroup.map F x₀ (FundamentalGroup.fromPath (.mk γ)))) =
    ContinuousMap.FreeHomotopySet.mapRight F
      (freeHomotopyLoopMap X x₀ (ConjClasses.mk (FundamentalGroup.fromPath (.mk γ))))
  have hmap : FundamentalGroup.map F x₀ (FundamentalGroup.fromPath (.mk γ)) =
      FundamentalGroup.fromPath (.mk (γ.map F.continuous)) := by
    ext
    change (FundamentalGroupoid.map F).map (Path.Homotopic.Quotient.mk γ) = _
    rw [FundamentalGroupoid.map_map, Path.Homotopic.Quotient.mk_map]
  rw [hmap, freeHomotopyLoopMap_mk_fromPath, freeHomotopyLoopMap_mk_fromPath,
    ContinuousMap.FreeHomotopySet.mapRight_mk]
  congr 1; ext z; obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z; simp

end FreeHomotopyConj

end TopologicalSpace

end
