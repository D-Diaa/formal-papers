module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs
public import PaperLib.Geometry.Hyperbolic.WeilPetersson.PuncturedModularTorus

import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.FreeGroup.Reduce
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Finite Stabilizers and Hyperelliptic Involution on `(1, 1)` Teichmüller Space

Establishes finite orbifold stabilizers and hyperelliptic involution symmetry on `(1, 1)`
bordered and cusped hyperbolic surfaces under standard Lean axioms.

## Main definitions

* `PaperLib.WeilPetersson.hyperellipticInvolutionAut`: the hyperelliptic involution on
  `Orientable 1 1` (`a₀ ↦ a₀⁻¹`, `b₀ ↦ a₀⁻¹ b₀⁻¹ a₀`, `p₀ ↦ b₀ p₀ b₀⁻¹`).

## Main results

* `PaperLib.WeilPetersson.finite_stabilizer_borderedMappingClassGroup_one_one`: finiteness of
  point stabilizers on `BorderedTeichmullerSpace 1 1 L`.
* `PaperLib.WeilPetersson.hyperellipticInvolutionAut_ne_one`: nontriviality of the hyperelliptic
  mapping class in `BorderedMappingClassGroup 1 1`.
* `PaperLib.WeilPetersson.hyperelliptic_mem_stabilizer_of_trace_lt_two`: Fricke trace `< 2`
  stabilizer criterion.
* `PaperLib.WeilPetersson.hyperellipticInvolutionAut_mem_stabilizer_puncturedModularTorus` and
  `PaperLib.WeilPetersson.one_lt_natCard_stabilizer_puncturedModularTorus`: nontrivial finite
  stabilizer on the punctured modular torus.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49,
  Princeton University Press, 2012, §2.2 & §5.1, ISBN 978-0-691-14794-9.
* S. A. Wolpert, *On the Weil–Petersson geometry of the moduli space of curves*, Amer. J. Math.
  107 (1985), 969–997.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric MulAction Set TopologicalSpace Topology
  UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti.SurfaceGroup WeilPetersson
open scoped commutatorElement MatrixGroups

namespace PaperLib.WeilPetersson

/-! ### 1. Free-Group Identification and Finite Stabilizers for `(1, 1)` -/

private def orientableOneOneEquivFreeGroupTwo : Orientable 1 1 ≃* FreeGroup (Fin 2) where
  toFun := Orientable.lift ![FreeGroup.of 0] ![FreeGroup.of 1]
    ![((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1)⁻¹] (by
      rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero]
      simp)
  invFun := FreeGroup.lift ![Orientable.a 1 1 0, Orientable.b 1 1 0]
  left_inv x := by
    refine DFunLike.congr_fun (Orientable.hom_ext
      (f := (FreeGroup.lift ![Orientable.a 1 1 0, Orientable.b 1 1 0]).comp
        (Orientable.lift ![FreeGroup.of 0] ![FreeGroup.of 1]
          ![((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1)⁻¹] _))
      (f' := MonoidHom.id (Orientable 1 1))
      (Fin.forall_fin_one.mpr (by simp))
      (Fin.forall_fin_one.mpr (by simp))
      (Fin.forall_fin_one.mpr ?_)) x
    have hrel := Orientable.orientableWord_a_b_peripheral 1 1
    rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, List.prod_cons, List.prod_nil, mul_one] at hrel
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, Orientable.lift_peripheral]
    change FreeGroup.lift ![Orientable.a 1 1 0, Orientable.b 1 1 0]
      ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1)⁻¹ =
      Orientable.peripheral 1 1 0
    simp only [map_inv, map_mul, FreeGroup.lift_apply_of]
    change ((Orientable.a 1 1 0)⁻¹ * (Orientable.b 1 1 0)⁻¹ *
      Orientable.a 1 1 0 * Orientable.b 1 1 0)⁻¹ = Orientable.peripheral 1 1 0
    exact (eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hrel)).symm
  right_inv x := by
    refine DFunLike.congr_fun (FreeGroup.ext_hom
      ((Orientable.lift ![FreeGroup.of 0] ![FreeGroup.of 1]
        ![((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1)⁻¹] _).comp
        (FreeGroup.lift ![Orientable.a 1 1 0, Orientable.b 1 1 0]))
      (MonoidHom.id _) fun i ↦ ?_) x
    fin_cases i <;> simp
  map_mul' := map_mul _

private def abelianizeOneOne : Orientable 1 1 →* Multiplicative (ℤ × ℤ) :=
  Orientable.lift ![Multiplicative.ofAdd (1, 0)] ![Multiplicative.ofAdd (0, 1)]
    ![1] (by
      rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero]
      simp)

private lemma isEssentialElement_a0 : IsEssentialElement (Orientable.a 1 1 0) := by
  refine ⟨fun h1 ↦ ?_, fun ⟨i, k, h, hh⟩ ↦ ?_⟩
  · have h2 := congrArg abelianizeOneOne h1
    simp [abelianizeOneOne] at h2
  · have h2 := congrArg abelianizeOneOne hh
    simp only [abelianizeOneOne, Orientable.lift_a, Matrix.cons_val_fin_one, map_mul, map_zpow,
      map_inv, Orientable.lift_peripheral, Fin.isValue, one_zpow, mul_one, mul_inv_cancel] at h2
    exact absurd h2 (by decide)

private lemma isEssentialElement_b0 : IsEssentialElement (Orientable.b 1 1 0) := by
  refine ⟨fun h1 ↦ ?_, fun ⟨i, k, h, hh⟩ ↦ ?_⟩
  · have h2 := congrArg abelianizeOneOne h1
    simp [abelianizeOneOne] at h2
  · have h2 := congrArg abelianizeOneOne hh
    simp only [abelianizeOneOne, Orientable.lift_b, Matrix.cons_val_fin_one, map_mul, map_zpow,
      map_inv, Orientable.lift_peripheral, Fin.isValue, one_zpow, mul_one, mul_inv_cancel] at h2
    exact absurd h2 (by decide)

private lemma norm_pow_eq_reduceCyclically {α : Type*} [DecidableEq α]
    (x : FreeGroup α) (n : ℕ) :
    FreeGroup.norm (x ^ (n + 1)) =
      2 * (FreeGroup.reduceCyclically.conjugator x.toWord).length +
        (n + 1) * (FreeGroup.reduceCyclically x.toWord).length := by
  rw [FreeGroup.norm, FreeGroup.toWord_pow,
    FreeGroup.reduceCyclically.reduce_flatten_replicate_succ FreeGroup.isReduced_toWord n]
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul, FreeGroup.invRev_length]
  ring

private lemma length_reduceCyclically_eq_of_isConj {α : Type*} [DecidableEq α]
    {x y w : FreeGroup α} (h : x = w * y * w⁻¹) :
    (FreeGroup.reduceCyclically x.toWord).length =
      (FreeGroup.reduceCyclically y.toWord).length := by
  let cx := (FreeGroup.reduceCyclically.conjugator x.toWord).length
  let cy := (FreeGroup.reduceCyclically.conjugator y.toWord).length
  let N := 2 * FreeGroup.norm w + 2 * cx + 2 * cy
  have h1 : FreeGroup.norm (x ^ (N + 1)) ≤
      2 * FreeGroup.norm w + FreeGroup.norm (y ^ (N + 1)) := by
    have hpow : x ^ (N + 1) = w * y ^ (N + 1) * w⁻¹ := by
      calc
        x ^ (N + 1) = (w * y * w⁻¹) ^ (N + 1) := congrArg (· ^ (N + 1)) h
        _ = w * y ^ (N + 1) * w⁻¹ := by simp
    rw [hpow]
    refine (FreeGroup.norm_mul_le _ _).trans ?_
    rw [FreeGroup.norm_inv_eq]
    linarith [FreeGroup.norm_mul_le w (y ^ (N + 1))]
  have h2 : FreeGroup.norm (y ^ (N + 1)) ≤
      2 * FreeGroup.norm w + FreeGroup.norm (x ^ (N + 1)) := by
    have hpow : y ^ (N + 1) = w⁻¹ * x ^ (N + 1) * w := by
      have hy' : y = w⁻¹ * x * w := by rw [h]; group
      calc
        y ^ (N + 1) = (w⁻¹ * x * w) ^ (N + 1) := congrArg (· ^ (N + 1)) hy'
        _ = w⁻¹ * x ^ (N + 1) * w := by
          simpa [MulAut.conj_apply] using (map_pow (MulAut.conj w⁻¹) x (N + 1)).symm
    rw [hpow]
    refine (FreeGroup.norm_mul_le _ _).trans ?_
    have hinv : FreeGroup.norm w⁻¹ = FreeGroup.norm w := FreeGroup.norm_inv_eq
    linarith [FreeGroup.norm_mul_le w⁻¹ (x ^ (N + 1))]
  rw [norm_pow_eq_reduceCyclically x N, norm_pow_eq_reduceCyclically y N] at h1 h2
  dsimp only [N, cx, cy] at h1 h2
  nlinarith

private lemma reduceCyclically_eq_self {α : Type*} [DecidableEq α] :
    ∀ {L : List (α × Bool)}, FreeGroup.IsCyclicallyReduced L →
      FreeGroup.reduceCyclically L = L
  | L, hL => by
    induction L using List.bidirectionalRec with
    | nil => simp
    | singleton _ => simp
    | cons_append a l b _ =>
      rw [FreeGroup.reduceCyclically.cons_append]
      have hneq : ¬ (b.1 = a.1 ∧ b.2 = !a.2) := by
        rintro ⟨h1, h2⟩
        have h3 := (FreeGroup.isCyclicallyReduced_cons_append_iff.mp hL).2 h1
        rw [h3] at h2
        cases a.2 <;> simp at h2
      simp [hneq]

private lemma isReduced_append_of_ne {α : Type*} {u v : List (α × Bool)}
    (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v)
    (hne : ∀ a ∈ u.getLast?, ∀ b ∈ v.head?, a.1 ≠ b.1) :
    FreeGroup.IsReduced (u ++ v) :=
  List.isChain_append.mpr ⟨hu, hv, fun a ha b hb h1 ↦ absurd h1 (hne a ha b hb)⟩

private lemma isCyclicallyReduced_comm_word {L : List (Fin 2 × Bool)}
    (hL : FreeGroup.IsReduced L) (hne : L ≠ [])
    (hhead : ∀ b, L.head? ≠ some (0, b)) (hlast : ∀ b, L.getLast? ≠ some (1, b)) :
    FreeGroup.IsCyclicallyReduced
      ([(0, false)] ++ L ++ [(1, false)] ++ FreeGroup.invRev L ++
        [(0, true)] ++ L ++ [(1, true)] ++ FreeGroup.invRev L) := by
  obtain ⟨c, t, hLct⟩ : ∃ c t, L = c :: t := by
    cases L with
    | nil => exact absurd rfl hne
    | cons c t => exact ⟨c, t, rfl⟩
  obtain ⟨u, d, hLud⟩ : ∃ u d, L = u ++ [d] := by
    rcases List.eq_nil_or_concat L with rfl | ⟨u, d, h⟩
    · exact absurd rfl hne
    · exact ⟨u, d, h.trans List.concat_eq_append⟩
  have hc0 : c.1 ≠ 0 := fun h0 ↦ hhead c.2 (by simp [hLct, ← h0])
  have hd1 : d.1 ≠ 1 := fun h1 ↦ hlast d.2 (by simp [hLud, ← h1])
  have hhd : L.head? = some c := by simp [hLct]
  have hgl : L.getLast? = some d := by simp [hLud]
  have hinv_hd : (FreeGroup.invRev L).head? = some (d.1, !d.2) := by
    rw [hLud, FreeGroup.invRev_append]; rfl
  have hinv_gl : (FreeGroup.invRev L).getLast? = some (c.1, !c.2) := by
    have heq : FreeGroup.invRev L = FreeGroup.invRev t ++ [(c.1, !c.2)] := by
      rw [hLct, FreeGroup.invRev_cons]; rfl
    rw [heq, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
  have hR_inv : FreeGroup.IsReduced (FreeGroup.invRev L) := FreeGroup.isReduced_invRev.mpr hL
  have h1 : FreeGroup.IsReduced ([(0, false)] ++ L) :=
    isReduced_append_of_ne (List.isChain_singleton _) hL fun a ha b hb ↦ by
      rw [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
      rw [hhd, Option.mem_def, Option.some.injEq] at hb
      subst ha hb; exact hc0.symm
  have h2 : FreeGroup.IsReduced ([(0, false)] ++ L ++ [(1, false)]) :=
    isReduced_append_of_ne h1 (List.isChain_singleton _) fun a ha b hb ↦ by
      rw [List.getLast?_append_of_ne_nil _ hne, hgl, Option.mem_def, Option.some.injEq] at ha
      rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
      subst ha hb; exact hd1
  have h3 : FreeGroup.IsReduced ([(0, false)] ++ L ++ [(1, false)] ++ FreeGroup.invRev L) :=
    isReduced_append_of_ne h2 hR_inv fun a ha b hb ↦ by
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
        Option.mem_def, Option.some.injEq] at ha
      rw [hinv_hd, Option.mem_def, Option.some.injEq] at hb
      subst ha hb; exact hd1.symm
  have h4 : FreeGroup.IsReduced
      ([(0, false)] ++ L ++ [(1, false)] ++ FreeGroup.invRev L ++ [(0, true)]) :=
    isReduced_append_of_ne h3 (List.isChain_singleton _) fun a ha b hb ↦ by
      have hne_inv : FreeGroup.invRev L ≠ [] := by
        intro h0
        have hl : L.length = 0 := by
          simpa [FreeGroup.invRev_length] using congrArg List.length h0
        exact hne (List.length_eq_zero_iff.mp hl)
      rw [List.getLast?_append_of_ne_nil _ hne_inv, hinv_gl,
        Option.mem_def, Option.some.injEq] at ha
      rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
      subst ha hb; exact hc0
  have h5 : FreeGroup.IsReduced
      ([(0, false)] ++ L ++ [(1, false)] ++ FreeGroup.invRev L ++ [(0, true)] ++ L) :=
    isReduced_append_of_ne h4 hL fun a ha b hb ↦ by
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
        Option.mem_def, Option.some.injEq] at ha
      rw [hhd, Option.mem_def, Option.some.injEq] at hb
      subst ha hb; exact hc0.symm
  have h6 : FreeGroup.IsReduced
      ([(0, false)] ++ L ++ [(1, false)] ++ FreeGroup.invRev L ++
        [(0, true)] ++ L ++ [(1, true)]) :=
    isReduced_append_of_ne h5 (List.isChain_singleton _) fun a ha b hb ↦ by
      rw [List.getLast?_append_of_ne_nil _ hne, hgl, Option.mem_def, Option.some.injEq] at ha
      rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
      subst ha hb; exact hd1
  have h7 : FreeGroup.IsReduced
      ([(0, false)] ++ L ++ [(1, false)] ++ FreeGroup.invRev L ++
        [(0, true)] ++ L ++ [(1, true)] ++ FreeGroup.invRev L) :=
    isReduced_append_of_ne h6 hR_inv fun a ha b hb ↦ by
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
        Option.mem_def, Option.some.injEq] at ha
      rw [hinv_hd, Option.mem_def, Option.some.injEq] at hb
      subst ha hb; exact hd1.symm
  refine ⟨h7, fun a ha b hb heq ↦ ?_⟩
  have hne_inv : FreeGroup.invRev L ≠ [] := by
    intro h0
    have hl : L.length = 0 := by
      simpa [FreeGroup.invRev_length] using congrArg List.length h0
    exact hne (List.length_eq_zero_iff.mp hl)
  rw [List.getLast?_append_of_ne_nil _ hne_inv, hinv_gl,
    Option.mem_def, Option.some.injEq] at ha
  have hhd_W : ([(0, false)] ++ L ++ [(1, false)] ++ FreeGroup.invRev L ++
      [(0, true)] ++ L ++ [(1, true)] ++ FreeGroup.invRev L).head? = some (0, false) := by
    simp
  rw [hhd_W, Option.mem_def, Option.some.injEq] at hb
  subst ha hb
  exact absurd heq hc0

private lemma exists_conj_of_freeGroupTwo_comm_aux :
    ∀ (n : ℕ) (φ : MulAut (FreeGroup (Fin 2))) (u v w : FreeGroup (Fin 2)),
      (u⁻¹ * v).toWord.length ≤ n →
      φ (FreeGroup.of 0) = u * FreeGroup.of 0 * u⁻¹ →
      φ (FreeGroup.of 1) = v * FreeGroup.of 1 * v⁻¹ →
      φ ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1) =
        w * ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1) * w⁻¹ →
      ∃ z : FreeGroup (Fin 2), φ = MulAut.conj z
  | n, φ, u, v, w, hlen, h0, h1, hcomm => by
    let φ' : MulAut (FreeGroup (Fin 2)) := MulAut.conj u⁻¹ * φ
    let v' : FreeGroup (Fin 2) := u⁻¹ * v
    let w' : FreeGroup (Fin 2) := u⁻¹ * w
    have h0' : φ' (FreeGroup.of 0) = FreeGroup.of 0 := by
      simp [φ', h0, mul_assoc]
    have h1' : φ' (FreeGroup.of 1) = v' * FreeGroup.of 1 * v'⁻¹ := by
      simp [φ', v', h1, mul_assoc]
    have hcomm' : (FreeGroup.of 0)⁻¹ * (v' * (FreeGroup.of 1)⁻¹ * v'⁻¹) *
        FreeGroup.of 0 * (v' * FreeGroup.of 1 * v'⁻¹) =
        w' * ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1) *
          w'⁻¹ := by
      have hm := congrArg (MulAut.conj u⁻¹) hcomm
      simp only [map_mul, map_inv] at hm
      rw [h0, h1] at hm
      simpa [φ', v', w', mul_assoc] using hm
    by_cases hnil : v'.toWord = []
    · have hv1 : v' = 1 := FreeGroup.toWord_eq_nil_iff.mp hnil
      have hφ1 : φ' = 1 := by
        apply MulEquiv.toMonoidHom_injective
        refine FreeGroup.ext_hom _ _ fun i ↦ ?_
        fin_cases i
        · exact h0'
        · simpa [hv1] using h1'
      refine ⟨u, ?_⟩
      ext z
      have hz : u⁻¹ * φ z * u = z := by
        simpa [φ', MulAut.mul_apply, MulAut.conj_apply] using DFunLike.congr_fun hφ1 z
      calc
        φ z = u * (u⁻¹ * φ z * u) * u⁻¹ := by group
        _ = u * z * u⁻¹ := by rw [hz]
    · have hne_n : 0 < n := lt_of_lt_of_le (List.length_pos_iff_ne_nil.mpr hnil) hlen
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne_n.ne'
      have hv'_len : v'.toWord.length ≤ m + 1 := hlen
      by_cases hhd0 : ∃ b : Bool, v'.toWord.head? = some (0, b)
      · obtain ⟨b, hb⟩ := hhd0
        let c : FreeGroup (Fin 2) := FreeGroup.mk [(0, b)]
        have hc_conj : c * FreeGroup.of 0 * c⁻¹ = FreeGroup.of 0 := by
          cases b
          · change (FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of 0 *
              ((FreeGroup.of (0 : Fin 2))⁻¹)⁻¹ = _
            group
          · change FreeGroup.of (0 : Fin 2) * FreeGroup.of 0 * (FreeGroup.of (0 : Fin 2))⁻¹ = _
            group
        have hc_len : ((u * c)⁻¹ * v).toWord.length ≤ m := by
          have hinv_c : c⁻¹ = FreeGroup.mk [(0, !b)] := by
            rw [show c = FreeGroup.mk [(0, b)] from rfl, FreeGroup.inv_mk]; rfl
          have heq : (u * c)⁻¹ * v = FreeGroup.mk [(0, !b)] * v' := by
            rw [mul_inv_rev, mul_assoc, hinv_c]
          rw [heq, FreeGroup.toWord_mk_mul_eq]
          simp only [Bool.not_not, hb, ↓reduceIte, List.length_tail]
          have hpos : 0 < v'.toWord.length := List.length_pos_iff_ne_nil.mpr hnil
          omega
        refine exists_conj_of_freeGroupTwo_comm_aux m φ (u * c) v w hc_len ?_ h1 hcomm
        calc
          φ (FreeGroup.of 0) = u * FreeGroup.of 0 * u⁻¹ := h0
          _ = u * (c * FreeGroup.of 0 * c⁻¹) * u⁻¹ := by rw [hc_conj]
          _ = (u * c) * FreeGroup.of 0 * (u * c)⁻¹ := by group
      · by_cases htl1 : ∃ b : Bool, v'.toWord.getLast? = some (1, b)
        · obtain ⟨b, hb⟩ := htl1
          let d : FreeGroup (Fin 2) := FreeGroup.mk [(1, b)]
          have hd_conj : d⁻¹ * FreeGroup.of 1 * d = FreeGroup.of 1 := by
            cases b
            · change ((FreeGroup.of (1 : Fin 2))⁻¹)⁻¹ * FreeGroup.of 1 *
                (FreeGroup.of (1 : Fin 2))⁻¹ = _
              group
            · change (FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of 1 * FreeGroup.of (1 : Fin 2) = _
              group
          have hd_len : (u⁻¹ * (v * d⁻¹)).toWord.length ≤ m := by
            have hinv_d : d⁻¹ = FreeGroup.mk [(1, !b)] := by
              rw [show d = FreeGroup.mk [(1, b)] from rfl, FreeGroup.inv_mk]; rfl
            have heq : u⁻¹ * (v * d⁻¹) = v' * FreeGroup.mk [(1, !b)] := by
              rw [← mul_assoc, hinv_d]
            rw [heq, FreeGroup.toWord_mul_mk_eq]
            simp only [Bool.not_not, hb, ↓reduceIte, List.length_dropLast]
            have hpos : 0 < v'.toWord.length := List.length_pos_iff_ne_nil.mpr hnil
            omega
          refine exists_conj_of_freeGroupTwo_comm_aux m φ u (v * d⁻¹) w hd_len h0 ?_ hcomm
          calc
            φ (FreeGroup.of 1) = v * FreeGroup.of 1 * v⁻¹ := h1
            _ = v * (d⁻¹ * FreeGroup.of 1 * d) * v⁻¹ := by rw [hd_conj]
            _ = (v * d⁻¹) * FreeGroup.of 1 * (v * d⁻¹)⁻¹ := by group
        · have hcyc := isCyclicallyReduced_comm_word FreeGroup.isReduced_toWord hnil
            (fun b hb ↦ hhd0 ⟨b, hb⟩) (fun b hb ↦ htl1 ⟨b, hb⟩)
          let W := [(0, false)] ++ v'.toWord ++ [(1, false)] ++ FreeGroup.invRev v'.toWord ++
            [(0, true)] ++ v'.toWord ++ [(1, true)] ++ FreeGroup.invRev v'.toWord
          have hW_eq : FreeGroup.mk W =
              (FreeGroup.of 0)⁻¹ * (v' * (FreeGroup.of 1)⁻¹ * v'⁻¹) *
                FreeGroup.of 0 * (v' * FreeGroup.of 1 * v'⁻¹) := by
            have h0f : FreeGroup.mk [(0, false)] = (FreeGroup.of (0 : Fin 2))⁻¹ := by
              rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
            have h1f : FreeGroup.mk [(1, false)] = (FreeGroup.of (1 : Fin 2))⁻¹ := by
              rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
            have h0t : FreeGroup.mk [(0, true)] = FreeGroup.of (0 : Fin 2) := rfl
            have h1t : FreeGroup.mk [(1, true)] = FreeGroup.of (1 : Fin 2) := rfl
            have hv'_pos : FreeGroup.mk v'.toWord = v' := FreeGroup.mk_toWord
            have hv'_neg : FreeGroup.mk (FreeGroup.invRev v'.toWord) = v'⁻¹ := by
              rw [← FreeGroup.inv_mk, FreeGroup.mk_toWord]
            simp only [W, ← FreeGroup.mul_mk, h0f, h1f, h0t, h1t, hv'_pos, hv'_neg, mul_assoc]
          have hW_word : (FreeGroup.mk W).toWord = W := by
            rw [FreeGroup.toWord_mk, hcyc.isReduced.reduce_eq]
          have hcomm_cyc : FreeGroup.IsCyclicallyReduced
              ([(0, false), (1, false), (0, true), (1, true)] : List (Fin 2 × Bool)) :=
            ⟨List.IsChain.cons_cons (by decide)
              (List.IsChain.cons_cons (by decide)
                (List.IsChain.cons_cons (by decide) (List.IsChain.singleton _))), by simp⟩
          have hcomm_word : ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ *
              FreeGroup.of 0 * FreeGroup.of 1 : FreeGroup (Fin 2)).toWord =
              [(0, false), (1, false), (0, true), (1, true)] := by
            rw [FreeGroup.toWord_mul, FreeGroup.toWord_mul, FreeGroup.toWord_mul,
              FreeGroup.toWord_inv, FreeGroup.toWord_inv, FreeGroup.toWord_of, FreeGroup.toWord_of]
            decide
          have hlen_cyc := length_reduceCyclically_eq_of_isConj (hW_eq.trans hcomm')
          rw [hW_word, reduceCyclically_eq_self hcyc, hcomm_word,
            reduceCyclically_eq_self hcomm_cyc] at hlen_cyc
          have hWlen : W.length = 4 + 4 * v'.toWord.length := by
            simp only [W, List.length_append, List.length_singleton, FreeGroup.invRev_length]
            omega
          have hpos : 0 < v'.toWord.length := List.length_pos_iff_ne_nil.mpr hnil
          rw [hWlen] at hlen_cyc
          simp only [List.length_cons, List.length_nil] at hlen_cyc
          omega

private lemma exists_conj_of_pure_oneOne_true {ψ : MulAut (Orientable 1 1)}
    (ha : ∃ u : Orientable 1 1, ψ (Orientable.a 1 1 0) = u * Orientable.a 1 1 0 * u⁻¹)
    (hb : ∃ v : Orientable 1 1, ψ (Orientable.b 1 1 0) = v * Orientable.b 1 1 0 * v⁻¹)
    (hp : ∃ w : Orientable 1 1, ψ (Orientable.peripheral 1 1 0) =
      w * Orientable.peripheral 1 1 0 * w⁻¹) :
    ∃ z : Orientable 1 1, ψ = MulAut.conj z := by
  let e := orientableOneOneEquivFreeGroupTwo
  let φ : MulAut (FreeGroup (Fin 2)) := (e.symm.trans ψ).trans e
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨w, hw⟩ := hp
  have hae : e.symm (FreeGroup.of 0) = Orientable.a 1 1 0 := by
    dsimp only [e, orientableOneOneEquivFreeGroupTwo]
    change FreeGroup.lift ![Orientable.a 1 1 0, Orientable.b 1 1 0] (FreeGroup.of 0) = _
    simp
  have hbe : e.symm (FreeGroup.of 1) = Orientable.b 1 1 0 := by
    dsimp only [e, orientableOneOneEquivFreeGroupTwo]
    change FreeGroup.lift ![Orientable.a 1 1 0, Orientable.b 1 1 0] (FreeGroup.of 1) = _
    simp
  have hea : e (Orientable.a 1 1 0) = FreeGroup.of 0 := by
    simpa [e] using congrArg e hae.symm
  have heb : e (Orientable.b 1 1 0) = FreeGroup.of 1 := by
    simpa [e] using congrArg e hbe.symm
  have h0' : φ (FreeGroup.of 0) = e u * FreeGroup.of 0 * (e u)⁻¹ := by
    change e (ψ (e.symm (FreeGroup.of 0))) = _
    rw [hae, hu, map_mul, map_mul, map_inv, hea]
  have h1' : φ (FreeGroup.of 1) = e v * FreeGroup.of 1 * (e v)⁻¹ := by
    change e (ψ (e.symm (FreeGroup.of 1))) = _
    rw [hbe, hv, map_mul, map_mul, map_inv, heb]
  have hp_comm : (Orientable.a 1 1 0)⁻¹ * (Orientable.b 1 1 0)⁻¹ *
      Orientable.a 1 1 0 * Orientable.b 1 1 0 = (Orientable.peripheral 1 1 0)⁻¹ := by
    have hrel := Orientable.orientableWord_a_b_peripheral 1 1
    rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, List.prod_cons, List.prod_nil, mul_one] at hrel
    exact eq_inv_of_mul_eq_one_left hrel
  have hep : e (Orientable.peripheral 1 1 0) =
      ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1)⁻¹ := by
    have hp' : Orientable.peripheral 1 1 0 = ((Orientable.a 1 1 0)⁻¹ * (Orientable.b 1 1 0)⁻¹ *
        Orientable.a 1 1 0 * Orientable.b 1 1 0)⁻¹ := by
      rw [hp_comm, inv_inv]
    rw [hp', map_inv, map_mul, map_mul, map_mul, map_inv, map_inv, hea, heb]
  have hcomm' : φ ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1) =
      e w * ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1) *
        (e w)⁻¹ := by
    have hpre : e.symm ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ *
        FreeGroup.of 0 * FreeGroup.of 1) = (Orientable.peripheral 1 1 0)⁻¹ := by
      simp only [map_mul, map_inv, hae, hbe, hp_comm]
    change e (ψ (e.symm _)) = _
    rw [hpre, map_inv, hw, mul_inv_rev, mul_inv_rev, inv_inv, map_mul, map_mul, map_inv, map_inv,
      hep, inv_inv]
    group
  obtain ⟨z₀, hz₀⟩ := exists_conj_of_freeGroupTwo_comm_aux (FreeGroup.norm ((e u)⁻¹ * e v) + 1)
    φ (e u) (e v) (e w) (Nat.le_succ _) h0' h1' hcomm'
  refine ⟨e.symm z₀, ?_⟩
  ext x
  have hx := DFunLike.congr_fun hz₀ (e x)
  dsimp only [φ, MulEquiv.trans_apply, MulAut.conj_apply] at hx
  rw [e.symm_apply_apply, ← e.apply_symm_apply z₀, ← map_inv, ← map_mul, ← map_mul] at hx
  exact e.injective hx

private def essentialCurveOfPureAut (ψ : pureBorderedAutSubgroup 1 1)
    {x : Orientable 1 1} (hx : IsEssentialElement x) : EssentialCurve 1 1 :=
  Quotient.mk (unorientedConjSetoid 1 1) ⟨ψ.1.symm x, by
    refine ⟨fun h1 ↦ hx.1 (ψ.1.symm.injective (h1.trans (map_one _).symm)),
      fun ⟨i, k, h, hh⟩ ↦ ?_⟩
    obtain ⟨s, hs⟩ := mem_pureBorderedAutSubgroup_iff.mp ψ.2
    obtain ⟨a, ha⟩ := hs i
    have hxp : x = (ψ.1 h * a) * (if s then .peripheral 1 1 i else (.peripheral 1 1 i)⁻¹) ^ k *
        (ψ.1 h * a)⁻¹ := by
      have h' := congrArg ψ.1 hh
      rw [ψ.1.apply_symm_apply] at h'
      rw [h', map_mul, map_mul, map_zpow, map_inv, ha, conj_zpow]
      group
    cases s with
    | true => exact hx.2 ⟨i, k, ψ.1 h * a, by simpa using hxp⟩
    | false => exact hx.2 ⟨i, -k, ψ.1 h * a, by simpa [inv_zpow'] using hxp⟩⟩

private lemma essentialCurveOfPureAut_congr {ψ₁ ψ₂ : pureBorderedAutSubgroup 1 1}
    (hq : (QuotientGroup.mk ψ₁ : BorderedMappingClassGroup 1 1) = QuotientGroup.mk ψ₂)
    {x : Orientable 1 1} (hx : IsEssentialElement x) :
    essentialCurveOfPureAut ψ₁ hx = essentialCurveOfPureAut ψ₂ hx := by
  obtain ⟨z, hz⟩ := (QuotientGroup.eq.mp hq : ψ₁⁻¹ * ψ₂ ∈ borderedInnerAutSubgroup 1 1)
  have hmul : (ψ₁⁻¹ * ψ₂).1 = MulAut.conj z := hz.symm
  have hz_act : ψ₂.1.symm x = z⁻¹ * ψ₁.1.symm x * (z⁻¹)⁻¹ := by
    have hz' : ψ₂.1 = ψ₁.1 * MulAut.conj z := by
      have := congrArg (fun g ↦ ψ₁.1 * g) hmul
      simpa [← MulAut.mul_def] using this
    apply ψ₂.1.injective
    rw [ψ₂.1.apply_symm_apply]
    have h2 : ψ₂.1 (z⁻¹ * ψ₁.1.symm x * (z⁻¹)⁻¹) =
        ψ₁.1 (MulAut.conj z (z⁻¹ * ψ₁.1.symm x * (z⁻¹)⁻¹)) := by
      simpa [MulAut.mul_apply] using DFunLike.congr_fun hz' (z⁻¹ * ψ₁.1.symm x * (z⁻¹)⁻¹)
    rw [h2]
    have hc : MulAut.conj z (z⁻¹ * ψ₁.1.symm x * (z⁻¹)⁻¹) = ψ₁.1.symm x := by
      rw [MulAut.conj_apply]; group
    rw [hc, ψ₁.1.apply_symm_apply]
  exact Quotient.sound ⟨z⁻¹, Or.inl hz_act⟩

private def essentialCurveOfMCG (δ : BorderedMappingClassGroup 1 1)
    {x : Orientable 1 1} (hx : IsEssentialElement x) : EssentialCurve 1 1 :=
  Quotient.liftOn' δ (fun ψ ↦ essentialCurveOfPureAut ψ hx) fun ψ₁ ψ₂ hrel ↦ by
    refine essentialCurveOfPureAut_congr ?_ hx
    exact Quotient.sound hrel

private lemma curveLength_essentialCurveOfMCG_eq_of_mem_stabilizer {L : Fin 1 → ℝ}
    {S : MarkedBorderedSurface 1 1 L} {δ : BorderedMappingClassGroup 1 1}
    (hδ : δ ∈ MulAction.stabilizer (BorderedMappingClassGroup 1 1)
      (α := BorderedTeichmullerSpace 1 1 L) (Quotient.mk (borderedTeichmullerSetoid 1 1 L) S))
    {x : Orientable 1 1} (hx : IsEssentialElement x) :
    curveLength (Quotient.mk (borderedTeichmullerSetoid 1 1 L) S) (essentialCurveOfMCG δ hx) =
      curveLength (Quotient.mk (borderedTeichmullerSetoid 1 1 L) S)
        (Quotient.mk (unorientedConjSetoid 1 1) ⟨x, hx⟩) := by
  induction δ using QuotientGroup.induction_on with | H ψ =>
  have hact : (Quotient.mk (borderedTeichmullerSetoid 1 1 L) (actPureBorderedAut ψ S) :
      BorderedTeichmullerSpace 1 1 L) =
      Quotient.mk (borderedTeichmullerSetoid 1 1 L) S := hδ
  obtain ⟨σ, _, hm⟩ := Quotient.exact (s := borderedTeichmullerSetoid 1 1 L) hact
  change pslTranslationLength (S.marking (ψ.1.symm x)).1 =
    pslTranslationLength (S.marking x).1
  have hmx := hm x
  change (S.marking x).1 = σ * (S.marking (ψ.1.symm x)).1 * σ⁻¹ at hmx
  rw [hmx, pslTranslationLength_conj]

private lemma conj_inv_mul_of_same_sign {χ₁ χ₂ : pureBorderedAutSubgroup 1 1}
    {y : Orientable 1 1} {s : Bool} {u₁ u₂ : Orientable 1 1}
    (h1 : χ₁.1 y = u₁ * (if s then y else y⁻¹) * u₁⁻¹)
    (h2 : χ₂.1 y = u₂ * (if s then y else y⁻¹) * u₂⁻¹) :
    ∃ z : Orientable 1 1, (χ₁⁻¹ * χ₂).1 y = z * y * z⁻¹ := by
  refine ⟨χ₁.1.symm u₂ * (χ₁.1.symm u₁)⁻¹, ?_⟩
  change χ₁.1.symm (χ₂.1 y) = _
  rw [h2, map_mul, map_mul, map_inv]
  cases s with
  | true =>
    simp only [↓reduceIte] at h1 ⊢
    have h1' := congrArg χ₁.1.symm h1
    rw [χ₁.1.symm_apply_apply, map_mul, map_mul, map_inv] at h1'
    have hy : χ₁.1.symm y = (χ₁.1.symm u₁)⁻¹ * y * χ₁.1.symm u₁ := by
      have := congrArg (fun t ↦ (χ₁.1.symm u₁)⁻¹ * t * χ₁.1.symm u₁) h1'
      simpa [mul_assoc] using this.symm
    rw [hy]; group
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    have h1' := congrArg χ₁.1.symm h1
    rw [χ₁.1.symm_apply_apply, map_mul, map_mul, map_inv, map_inv] at h1'
    have hy : χ₁.1.symm y⁻¹ = (χ₁.1.symm u₁)⁻¹ * y * χ₁.1.symm u₁ := by
      have := congrArg (fun t ↦ (χ₁.1.symm u₁)⁻¹ * t * χ₁.1.symm u₁) h1'
      simpa [mul_assoc] using this.symm
    rw [hy]; group

/-- Every point `Y : BorderedTeichmullerSpace 1 1 L` has finite stabilizer in
`BorderedMappingClassGroup 1 1`. -/
theorem finite_stabilizer_borderedMappingClassGroup_one_one {L : Fin 1 → ℝ}
    (Y : BorderedTeichmullerSpace 1 1 L) :
    Finite (MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y) := by
  induction Y using Quotient.inductionOn with | h S =>
  let Y₀ : BorderedTeichmullerSpace 1 1 L := Quotient.mk (borderedTeichmullerSetoid 1 1 L) S
  let ηa := Quotient.mk (unorientedConjSetoid 1 1) ⟨Orientable.a 1 1 0, isEssentialElement_a0⟩
  let ηb := Quotient.mk (unorientedConjSetoid 1 1) ⟨Orientable.b 1 1 0, isEssentialElement_b0⟩
  have hfin_a : Finite {η : EssentialCurve 1 1 | curveLength Y₀ η ≤ curveLength Y₀ ηa} :=
    finite_essentialCurve_curveLength_le Y₀ (curveLength Y₀ ηa)
  have hfin_b : Finite {η : EssentialCurve 1 1 | curveLength Y₀ η ≤ curveLength Y₀ ηb} :=
    finite_essentialCurve_curveLength_le Y₀ (curveLength Y₀ ηb)
  let F := {η : EssentialCurve 1 1 | curveLength Y₀ η ≤ curveLength Y₀ ηa} ×
    {η : EssentialCurve 1 1 | curveLength Y₀ η ≤ curveLength Y₀ ηb}
  let Φ : MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y₀ → F := fun δ ↦
    (⟨essentialCurveOfMCG δ.1 isEssentialElement_a0,
      le_of_eq (curveLength_essentialCurveOfMCG_eq_of_mem_stabilizer δ.2 isEssentialElement_a0)⟩,
     ⟨essentialCurveOfMCG δ.1 isEssentialElement_b0,
      le_of_eq (curveLength_essentialCurveOfMCG_eq_of_mem_stabilizer δ.2 isEssentialElement_b0)⟩)
  have hfib : ∀ p : F, Finite {δ : MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y₀ //
      Φ δ = p} := fun p ↦ by
    by_cases hne : Nonempty {δ : MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y₀ //
        Φ δ = p}
    · obtain ⟨δ₀, hδ₀⟩ := hne
      let ψ₀ : pureBorderedAutSubgroup 1 1 := Quotient.out δ₀.1
      have hψ₀ : QuotientGroup.mk ψ₀ = δ₀.1 := Quotient.out_eq δ₀.1
      have hrel_a (δ : {δ : MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y₀ //
          Φ δ = p}) : ∃ s_a : Bool, ∃ u_a : Orientable 1 1,
          (ψ₀ * (Quotient.out δ.1.1)⁻¹).1 (Orientable.a 1 1 0) =
            u_a * (if s_a then Orientable.a 1 1 0 else (Orientable.a 1 1 0)⁻¹) * u_a⁻¹ := by
        let ψ := Quotient.out δ.1.1
        have hψ : QuotientGroup.mk ψ = δ.1.1 := Quotient.out_eq δ.1.1
        have heq_a : essentialCurveOfPureAut ψ₀ isEssentialElement_a0 =
            essentialCurveOfPureAut ψ isEssentialElement_a0 := by
          have := congrArg (fun t : F ↦ t.1.1) (hδ₀.trans δ.2.symm)
          simpa [Φ, essentialCurveOfMCG, ← hψ₀, ← hψ] using this
        obtain ⟨h, hh⟩ := Quotient.exact heq_a
        change ψ.1.symm (Orientable.a 1 1 0) = h * ψ₀.1.symm (Orientable.a 1 1 0) * h⁻¹ ∨
          ψ.1.symm (Orientable.a 1 1 0) = h * (ψ₀.1.symm (Orientable.a 1 1 0))⁻¹ * h⁻¹ at hh
        rcases hh with hh | hh
        · refine ⟨true, ψ₀.1 h, ?_⟩
          have h' := congrArg ψ₀.1 hh
          simpa [MulAut.mul_apply, map_mul, map_inv] using h'
        · refine ⟨false, ψ₀.1 h, ?_⟩
          have h' := congrArg ψ₀.1 hh
          simpa [MulAut.mul_apply, map_mul, map_inv] using h'
      have hrel_b (δ : {δ : MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y₀ //
          Φ δ = p}) : ∃ s_b : Bool, ∃ u_b : Orientable 1 1,
          (ψ₀ * (Quotient.out δ.1.1)⁻¹).1 (Orientable.b 1 1 0) =
            u_b * (if s_b then Orientable.b 1 1 0 else (Orientable.b 1 1 0)⁻¹) * u_b⁻¹ := by
        let ψ := Quotient.out δ.1.1
        have hψ : QuotientGroup.mk ψ = δ.1.1 := Quotient.out_eq δ.1.1
        have heq_b : essentialCurveOfPureAut ψ₀ isEssentialElement_b0 =
            essentialCurveOfPureAut ψ isEssentialElement_b0 := by
          have := congrArg (fun t : F ↦ t.2.1) (hδ₀.trans δ.2.symm)
          simpa [Φ, essentialCurveOfMCG, ← hψ₀, ← hψ] using this
        obtain ⟨h, hh⟩ := Quotient.exact heq_b
        change ψ.1.symm (Orientable.b 1 1 0) = h * ψ₀.1.symm (Orientable.b 1 1 0) * h⁻¹ ∨
          ψ.1.symm (Orientable.b 1 1 0) = h * (ψ₀.1.symm (Orientable.b 1 1 0))⁻¹ * h⁻¹ at hh
        rcases hh with hh | hh
        · refine ⟨true, ψ₀.1 h, ?_⟩
          have h' := congrArg ψ₀.1 hh
          simpa [MulAut.mul_apply, map_mul, map_inv] using h'
        · refine ⟨false, ψ₀.1 h, ?_⟩
          have h' := congrArg ψ₀.1 hh
          simpa [MulAut.mul_apply, map_mul, map_inv] using h'
      have hrel_p (δ : {δ : MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y₀ //
          Φ δ = p}) : ∃ s_p : Bool, ∃ u_p : Orientable 1 1,
          (ψ₀ * (Quotient.out δ.1.1)⁻¹).1 (Orientable.peripheral 1 1 0) =
            u_p * (if s_p then Orientable.peripheral 1 1 0 else (Orientable.peripheral 1 1 0)⁻¹) *
              u_p⁻¹ := by
        obtain ⟨s_p, hs_p⟩ := (mem_pureBorderedAutSubgroup_iff.mp
          (ψ₀ * (Quotient.out δ.1.1)⁻¹).2)
        exact ⟨s_p, hs_p 0⟩
      let signTriple : {δ : MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y₀ // Φ δ = p} →
          Bool × Bool × Bool :=
        fun δ ↦ ((hrel_a δ).choose, (hrel_b δ).choose, (hrel_p δ).choose)
      refine Finite.of_injective signTriple fun δ₁ δ₂ hsig ↦ ?_
      have hsa : (hrel_a δ₁).choose = (hrel_a δ₂).choose := congrArg Prod.fst hsig
      have hsb : (hrel_b δ₁).choose = (hrel_b δ₂).choose := congrArg (fun x ↦ x.2.1) hsig
      have hsp : (hrel_p δ₁).choose = (hrel_p δ₂).choose := congrArg (fun x ↦ x.2.2) hsig
      obtain ⟨u₁, hu₁⟩ := (hrel_a δ₁).choose_spec
      obtain ⟨u₂, hu₂⟩ := (hrel_a δ₂).choose_spec
      obtain ⟨v₁, hv₁⟩ := (hrel_b δ₁).choose_spec
      obtain ⟨v₂, hv₂⟩ := (hrel_b δ₂).choose_spec
      obtain ⟨w₁, hw₁⟩ := (hrel_p δ₁).choose_spec
      obtain ⟨w₂, hw₂⟩ := (hrel_p δ₂).choose_spec
      rw [← hsa] at hu₂
      rw [← hsb] at hv₂
      rw [← hsp] at hw₂
      obtain ⟨za, hza⟩ := conj_inv_mul_of_same_sign hu₁ hu₂
      obtain ⟨zb, hzb⟩ := conj_inv_mul_of_same_sign hv₁ hv₂
      obtain ⟨zp, hzp⟩ := conj_inv_mul_of_same_sign hw₁ hw₂
      obtain ⟨z, hz⟩ := exists_conj_of_pure_oneOne_true ⟨za, hza⟩ ⟨zb, hzb⟩ ⟨zp, hzp⟩
      have hmk_eq : (QuotientGroup.mk (ψ₀ * (Quotient.out δ₁.1.1)⁻¹) :
          BorderedMappingClassGroup 1 1) =
          QuotientGroup.mk (ψ₀ * (Quotient.out δ₂.1.1)⁻¹) := by
        refine QuotientGroup.eq.mpr ⟨z, hz.symm⟩
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, Quotient.out_eq] at hmk_eq
      have hinv_eq : δ₁.1.1⁻¹ = δ₂.1.1⁻¹ := mul_left_cancel hmk_eq
      exact Subtype.ext (Subtype.ext (inv_inj.mp hinv_eq))
    · have : IsEmpty {δ : MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y₀ // Φ δ = p} :=
        not_nonempty_iff.mp hne
      exact Finite.of_subsingleton
  change Finite (MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y₀)
  exact Finite.of_equiv ((y : F) × {x // Φ x = y}) (Equiv.sigmaFiberEquiv Φ)

/-! ### 2. Hyperelliptic Involution on `(1, 1)` Surfaces -/

private def hyperellipticMulAut : MulAut (Orientable 1 1) :=
  let a0 := Orientable.a 1 1 0
  let b0 := Orientable.b 1 1 0
  let p0 := Orientable.peripheral 1 1 0
  have hrel : a0⁻¹ * b0⁻¹ * a0 * b0 * p0 = 1 := by
    have h := Orientable.orientableWord_a_b_peripheral 1 1
    rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, List.prod_cons, List.prod_nil, mul_one] at h
    exact h
  have hf : orientableWord ![a0⁻¹] ![a0⁻¹ * b0⁻¹ * a0] ![b0 * p0 * b0⁻¹] = 1 := by
    rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, List.prod_cons, List.prod_nil, mul_one]
    simp only [Matrix.cons_val_fin_one]
    have h1 : (a0⁻¹)⁻¹ * (a0⁻¹ * b0⁻¹ * a0)⁻¹ * a0⁻¹ * (a0⁻¹ * b0⁻¹ * a0) * (b0 * p0 * b0⁻¹) =
        b0 * (a0⁻¹ * b0⁻¹ * a0 * b0 * p0) * b0⁻¹ := by group
    rw [h1, hrel, mul_one, mul_inv_cancel]
  let f := Orientable.lift ![a0⁻¹] ![a0⁻¹ * b0⁻¹ * a0] ![b0 * p0 * b0⁻¹] hf
  have hff : f.comp f = MonoidHom.id (Orientable 1 1) := by
    refine Orientable.hom_ext
      (Fin.forall_fin_one.mpr (by dsimp only [f, a0]; simp))
      (Fin.forall_fin_one.mpr (by
        dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, f, a0, b0]
        simp only [Orientable.lift_b, Orientable.lift_a, Matrix.cons_val_fin_one, map_mul,
          map_inv]
        group))
      (Fin.forall_fin_one.mpr (by
        have hp_eq : p0 = (a0⁻¹ * b0⁻¹ * a0 * b0)⁻¹ := eq_inv_of_mul_eq_one_right hrel
        have ha2 : f (f a0) = a0 := by dsimp only [f, a0]; simp
        have hb2 : f (f b0) = b0 := by
          dsimp only [f, a0, b0]
          simp only [Orientable.lift_b, Orientable.lift_a, Matrix.cons_val_fin_one, map_mul,
            map_inv]
          group
        calc
          f (f p0) = f (f (a0⁻¹ * b0⁻¹ * a0 * b0)⁻¹) := congrArg (fun x ↦ f (f x)) hp_eq
          _ = ((f (f a0))⁻¹ * (f (f b0))⁻¹ * f (f a0) * f (f b0))⁻¹ := by
            simp only [map_inv, map_mul]
          _ = (a0⁻¹ * b0⁻¹ * a0 * b0)⁻¹ := by rw [ha2, hb2]
          _ = p0 := hp_eq.symm))
  { toFun := f
    invFun := f
    left_inv := fun x ↦ DFunLike.congr_fun hff x
    right_inv := fun x ↦ DFunLike.congr_fun hff x
    map_mul' := map_mul f }

/-- The hyperelliptic involution on `Orientable 1 1` (`a₀ ↦ a₀⁻¹`, `b₀ ↦ a₀⁻¹ b₀⁻¹ a₀`,
`p₀ ↦ b₀ p₀ b₀⁻¹`), viewed in `pureBorderedAutSubgroup 1 1`. -/
def hyperellipticInvolutionAut : pureBorderedAutSubgroup 1 1 :=
  ⟨hyperellipticMulAut, mem_pureBorderedAutSubgroup_iff.mpr
    ⟨true, Fin.forall_fin_one.mpr ⟨Orientable.b 1 1 0, by
      change Orientable.lift _ _ _ _ (Orientable.peripheral 1 1 0) = _
      simp⟩⟩⟩

/-- The hyperelliptic involution is nontrivial in `BorderedMappingClassGroup 1 1`. -/
theorem hyperellipticInvolutionAut_ne_one :
    (QuotientGroup.mk hyperellipticInvolutionAut : BorderedMappingClassGroup 1 1) ≠ 1 := by
  intro h1
  obtain ⟨z, hz⟩ := (QuotientGroup.eq_one_iff hyperellipticInvolutionAut).mp h1
  have ha : hyperellipticInvolutionAut.1 (Orientable.a 1 1 0) =
      MulAut.conj z (Orientable.a 1 1 0) :=
    DFunLike.congr_fun hz.symm (Orientable.a 1 1 0)
  have hfa : hyperellipticInvolutionAut.1 (Orientable.a 1 1 0) = (Orientable.a 1 1 0)⁻¹ := by
    change Orientable.lift _ _ _ _ (Orientable.a 1 1 0) = _
    simp
  rw [hfa] at ha
  have hab := congrArg abelianizeOneOne ha
  have ha0 : abelianizeOneOne (Orientable.a 1 1 0) =
      Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) := by
    simp [abelianizeOneOne]
  simp only [map_inv, map_mul, MulAut.conj_apply, ha0] at hab
  have hcancel : abelianizeOneOne z * Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) *
      (abelianizeOneOne z)⁻¹ = Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) := by
    rw [mul_comm (abelianizeOneOne z), mul_assoc, mul_inv_cancel, mul_one]
  rw [hcancel] at hab
  exact absurd hab (by decide)

private lemma comm_diff_mul_eq (A : SL(2, ℝ)) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    ((A : Matrix (Fin 2) (Fin 2) ℝ) * B - B * (A : Matrix (Fin 2) (Fin 2) ℝ)) *
      (A : Matrix (Fin 2) (Fin 2) ℝ) =
      ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((A : Matrix (Fin 2) (Fin 2) ℝ) * B - B * (A : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := A
  have hdet : M.det = 1 := A.det_coe
  have hsq : M ^ 2 = M.trace • M - 1 := by
    simpa [hdet] using Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two M
  have hinv_mul : M * (M.trace • 1 - M) = 1 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← sq, hsq]
    abel
  have hinv_eq : ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = M.trace • 1 - M := by
    have hmulA : ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * M = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one]
    calc
      ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
          = ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (M * (M.trace • 1 - M)) := by
        rw [hinv_mul, mul_one]
      _ = (((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * M) * (M.trace • 1 - M) := by
        rw [Matrix.mul_assoc]
      _ = M.trace • 1 - M := by rw [hmulA, one_mul]
  rw [hinv_eq]
  change (M * B - B * M) * M = (M.trace • 1 - M) * (M * B - B * M)
  calc
    (M * B - B * M) * M = M * B * M - B * M ^ 2 := by
      rw [Matrix.sub_mul]
      congr 1
      rw [Matrix.mul_assoc, ← sq]
    _ = M * B * M - B * (M.trace • M - 1) := by rw [hsq]
    _ = M * B * M - M.trace • (B * M) + B := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]; abel
    _ = (M.trace • M - M ^ 2) * B + M * B * M - M.trace • (B * M) := by
      have h1 : M.trace • M - M ^ 2 = 1 := by rw [hsq]; abel
      rw [h1, one_mul]; abel
    _ = (M.trace • 1 - M) * (M * B - B * M) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
        sq]
      abel

/-- For any marked `(1, 1)` surface `S` whose handle generators `(a₀, b₀)` lift to `M, N ∈ SL(2, ℝ)`
with `tr ⁅M, N⁆ < 2`, the hyperelliptic involution stabilizes `⟦S⟧`. Explicitly,
`C := M * N - N * M` has `0 < det C`, `K := (1 / √(det C)) • C ∈ SL(2, ℝ)` satisfies
`K * M * K⁻¹ = M⁻¹` and `K * N * K⁻¹ = N⁻¹`, and `σ' := (S.marking a₀)⁻¹ * K` conjugates the
hyperelliptic marking back to `S.marking`. -/
theorem hyperelliptic_mem_stabilizer_of_trace_lt_two {L : Fin 1 → ℝ}
    (S : MarkedBorderedSurface 1 1 L) {M N : SL(2, ℝ)}
    (hM : (M : PSL(2, ℝ)) = S.marking (Orientable.a 1 1 0))
    (hN : (N : PSL(2, ℝ)) = S.marking (Orientable.b 1 1 0))
    (htr : ((⁅M, N⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace < 2) :
    (QuotientGroup.mk hyperellipticInvolutionAut : BorderedMappingClassGroup 1 1) ∈
      MulAction.stabilizer (BorderedMappingClassGroup 1 1)
        (α := BorderedTeichmullerSpace 1 1 L)
        (Quotient.mk (borderedTeichmullerSetoid 1 1 L) S) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    (M : Matrix (Fin 2) (Fin 2) ℝ) * N - N * M
  have hdet_eq : ((⁅M, N⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace - 2 = -C.det :=
    Matrix.SpecialLinearGroup.trace_commutatorElement_sub_two_fin_two M N
  have hdet_pos : 0 < C.det := by linarith
  let d : ℝ := Real.sqrt C.det
  let K_mat : Matrix (Fin 2) (Fin 2) ℝ := (1 / d) • C
  have hK_det : K_mat.det = 1 := by
    simp only [K_mat, Matrix.det_smul, Fintype.card_fin]
    have hd_sq : d ^ 2 = C.det := Real.sq_sqrt hdet_pos.le
    rw [one_div, inv_pow, hd_sq, inv_mul_cancel₀ hdet_pos.ne']
  let K : SL(2, ℝ) := ⟨K_mat, hK_det⟩
  have hKM : K * M * K⁻¹ = M⁻¹ := by
    have h1 : K * M = M⁻¹ * K := Subtype.ext <| by
      change K_mat * (M : Matrix (Fin 2) (Fin 2) ℝ) =
        ((M⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * K_mat
      dsimp only [K_mat]
      rw [Matrix.smul_mul, Matrix.mul_smul, comm_diff_mul_eq M (N : Matrix (Fin 2) (Fin 2) ℝ)]
    calc
      K * M * K⁻¹ = (M⁻¹ * K) * K⁻¹ := by rw [h1]
      _ = M⁻¹ := by simp
  have hKN : K * N * K⁻¹ = N⁻¹ := by
    have h1 : K * N = N⁻¹ * K := Subtype.ext <| by
      change K_mat * (N : Matrix (Fin 2) (Fin 2) ℝ) =
        ((N⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * K_mat
      have hcomm_neg : C = -((N : Matrix (Fin 2) (Fin 2) ℝ) * (M : Matrix (Fin 2) (Fin 2) ℝ) -
          (M : Matrix (Fin 2) (Fin 2) ℝ) * (N : Matrix (Fin 2) (Fin 2) ℝ)) := by
        dsimp only [C]; abel
      rw [show K_mat = (1 / d) • C from rfl, hcomm_neg, smul_neg, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
        comm_diff_mul_eq N (M : Matrix (Fin 2) (Fin 2) ℝ)]
    calc
      K * N * K⁻¹ = (N⁻¹ * K) * K⁻¹ := by rw [h1]
      _ = N⁻¹ := by simp
  have hKM_psl : (K : PSL(2, ℝ)) * (S.marking (Orientable.a 1 1 0)).1 * (K : PSL(2, ℝ))⁻¹ =
      ((S.marking (Orientable.a 1 1 0)).1)⁻¹ := by
    rw [← hM, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_inv, hKM]
  have hKN_psl : (K : PSL(2, ℝ)) * (S.marking (Orientable.b 1 1 0)).1 * (K : PSL(2, ℝ))⁻¹ =
      ((S.marking (Orientable.b 1 1 0)).1)⁻¹ := by
    rw [← hN, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_inv, hKN]
  let σ' : PSL(2, ℝ) := (S.marking (Orientable.a 1 1 0)).1⁻¹ * (K : PSL(2, ℝ))
  have hsymm : hyperellipticInvolutionAut.1.symm = hyperellipticInvolutionAut.1 := rfl
  have hconj_x : ∀ x : Orientable 1 1, (S.marking x).1 =
      σ' * (S.marking (hyperellipticInvolutionAut.1.symm x)).1 * σ'⁻¹ := by
    intro x
    let f₁ : Orientable 1 1 →* PSL(2, ℝ) :=
      { toFun := fun y ↦ (S.marking y).1
        map_one' := by simp
        map_mul' := fun y z ↦ by simp }
    let f₂ : Orientable 1 1 →* PSL(2, ℝ) :=
      { toFun := fun y ↦ σ' * (S.marking (hyperellipticInvolutionAut.1.symm y)).1 * σ'⁻¹
        map_one' := by simp
        map_mul' := fun y z ↦ by simp only [map_mul, Subgroup.coe_mul]; group }
    have hf_ab : ∀ w : FreeGroup (Fin 2),
        f₁ (orientableOneOneEquivFreeGroupTwo.symm w) =
          f₂ (orientableOneOneEquivFreeGroupTwo.symm w) := by
      intro w
      refine DFunLike.congr_fun (FreeGroup.ext_hom
        (f₁.comp orientableOneOneEquivFreeGroupTwo.symm.toMonoidHom)
        (f₂.comp orientableOneOneEquivFreeGroupTwo.symm.toMonoidHom) fun i ↦ ?_) w
      have h0e : orientableOneOneEquivFreeGroupTwo.symm (FreeGroup.of 0) =
          Orientable.a 1 1 0 := by
        dsimp only [orientableOneOneEquivFreeGroupTwo]
        change FreeGroup.lift ![Orientable.a 1 1 0, Orientable.b 1 1 0] (FreeGroup.of 0) = _
        simp
      have h1e : orientableOneOneEquivFreeGroupTwo.symm (FreeGroup.of 1) =
          Orientable.b 1 1 0 := by
        dsimp only [orientableOneOneEquivFreeGroupTwo]
        change FreeGroup.lift ![Orientable.a 1 1 0, Orientable.b 1 1 0] (FreeGroup.of 1) = _
        simp
      fin_cases i
      · have ha_inv : hyperellipticInvolutionAut.1.symm (Orientable.a 1 1 0) =
            (Orientable.a 1 1 0)⁻¹ := by
          rw [hsymm]
          change Orientable.lift _ _ _ _ (Orientable.a 1 1 0) = _
          simp
        change f₁ (orientableOneOneEquivFreeGroupTwo.symm (FreeGroup.of 0)) =
          f₂ (orientableOneOneEquivFreeGroupTwo.symm (FreeGroup.of 0))
        rw [h0e]
        change (S.marking (Orientable.a 1 1 0)).1 =
          σ' * (S.marking (hyperellipticInvolutionAut.1.symm (Orientable.a 1 1 0))).1 * σ'⁻¹
        rw [ha_inv, map_inv, Subgroup.coe_inv]
        dsimp only [σ']
        calc
          (S.marking (Orientable.a 1 1 0)).1
              = (S.marking (Orientable.a 1 1 0)).1⁻¹ *
                  ((S.marking (Orientable.a 1 1 0)).1 * (S.marking (Orientable.a 1 1 0)).1) := by
            group
          _ = (S.marking (Orientable.a 1 1 0)).1⁻¹ *
                ((K : PSL(2, ℝ)) * ((S.marking (Orientable.a 1 1 0)).1)⁻¹ * (K : PSL(2, ℝ))⁻¹) *
                (S.marking (Orientable.a 1 1 0)).1 := by
            have hinv : (K : PSL(2, ℝ)) * ((S.marking (Orientable.a 1 1 0)).1)⁻¹ *
                (K : PSL(2, ℝ))⁻¹ = (S.marking (Orientable.a 1 1 0)).1 := by
              have := congrArg Inv.inv hKM_psl
              simpa [mul_assoc] using this
            rw [hinv]; group
          _ = ((S.marking (Orientable.a 1 1 0)).1⁻¹ * (K : PSL(2, ℝ))) *
                ((S.marking (Orientable.a 1 1 0)).1)⁻¹ *
                ((S.marking (Orientable.a 1 1 0)).1⁻¹ * (K : PSL(2, ℝ)))⁻¹ := by group
      · have hb_inv : hyperellipticInvolutionAut.1.symm (Orientable.b 1 1 0) =
            (Orientable.a 1 1 0)⁻¹ * (Orientable.b 1 1 0)⁻¹ * Orientable.a 1 1 0 := by
          rw [hsymm]
          change Orientable.lift _ _ _ _ (Orientable.b 1 1 0) = _
          simp
        change f₁ (orientableOneOneEquivFreeGroupTwo.symm (FreeGroup.of 1)) =
          f₂ (orientableOneOneEquivFreeGroupTwo.symm (FreeGroup.of 1))
        rw [h1e]
        change (S.marking (Orientable.b 1 1 0)).1 =
          σ' * (S.marking (hyperellipticInvolutionAut.1.symm (Orientable.b 1 1 0))).1 * σ'⁻¹
        rw [hb_inv, map_mul, map_mul, map_inv, map_inv, Subgroup.coe_mul, Subgroup.coe_mul,
          Subgroup.coe_inv, Subgroup.coe_inv]
        have hKa_inv : (K : PSL(2, ℝ)) * ((S.marking (Orientable.a 1 1 0)).1)⁻¹ *
            (K : PSL(2, ℝ))⁻¹ = (S.marking (Orientable.a 1 1 0)).1 := by
          have := congrArg Inv.inv hKM_psl
          simpa [mul_assoc] using this
        have hKb_inv : (K : PSL(2, ℝ)) * ((S.marking (Orientable.b 1 1 0)).1)⁻¹ *
            (K : PSL(2, ℝ))⁻¹ = (S.marking (Orientable.b 1 1 0)).1 := by
          have := congrArg Inv.inv hKN_psl
          simpa [mul_assoc] using this
        dsimp only [σ']
        calc
          (S.marking (Orientable.b 1 1 0)).1
              = (S.marking (Orientable.a 1 1 0)).1⁻¹ *
                  ((S.marking (Orientable.a 1 1 0)).1 * (S.marking (Orientable.b 1 1 0)).1 *
                    ((S.marking (Orientable.a 1 1 0)).1)⁻¹) *
                  (S.marking (Orientable.a 1 1 0)).1 := by group
          _ = (S.marking (Orientable.a 1 1 0)).1⁻¹ *
                (((K : PSL(2, ℝ)) * ((S.marking (Orientable.a 1 1 0)).1)⁻¹ * (K : PSL(2, ℝ))⁻¹) *
                 ((K : PSL(2, ℝ)) * ((S.marking (Orientable.b 1 1 0)).1)⁻¹ * (K : PSL(2, ℝ))⁻¹) *
                 ((K : PSL(2, ℝ)) * (S.marking (Orientable.a 1 1 0)).1 * (K : PSL(2, ℝ))⁻¹)) *
                (S.marking (Orientable.a 1 1 0)).1 := by
            rw [hKa_inv, hKb_inv, hKM_psl]
          _ = ((S.marking (Orientable.a 1 1 0)).1⁻¹ * (K : PSL(2, ℝ))) *
                (((S.marking (Orientable.a 1 1 0)).1)⁻¹ *
                 ((S.marking (Orientable.b 1 1 0)).1)⁻¹ *
                 (S.marking (Orientable.a 1 1 0)).1) *
                ((S.marking (Orientable.a 1 1 0)).1⁻¹ * (K : PSL(2, ℝ)))⁻¹ := by group
    simpa [f₁, f₂] using
      (orientableOneOneEquivFreeGroupTwo.symm_apply_apply x ▸
        hf_ab (orientableOneOneEquivFreeGroupTwo x))
  change Quotient.mk (borderedTeichmullerSetoid 1 1 L)
      (actPureBorderedAut hyperellipticInvolutionAut S) =
    Quotient.mk (borderedTeichmullerSetoid 1 1 L) S
  refine Quotient.sound (s := borderedTeichmullerSetoid 1 1 L) ⟨σ', ?_, hconj_x⟩
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hg
    obtain ⟨x, hx⟩ := S.marking.surjective ⟨g, hg⟩
    refine ⟨(S.marking (hyperellipticInvolutionAut.1.symm x)).1, (S.marking _).2, ?_⟩
    rw [← hconj_x x]
    exact congrArg Subtype.val hx
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨y, hy⟩ := S.marking.surjective ⟨γ, hγ⟩
    have hy' : γ = (S.marking (hyperellipticInvolutionAut.1.symm
        (hyperellipticInvolutionAut.1 y))).1 := by
      rw [hsymm]
      have hsq : hyperellipticInvolutionAut.1 (hyperellipticInvolutionAut.1 y) = y :=
        hyperellipticMulAut.apply_symm_apply y
      rw [hsq]
      exact (congrArg Subtype.val hy).symm
    rw [hy', ← hconj_x (hyperellipticInvolutionAut.1 y)]
    exact (S.marking _).2

/-! ### 3. Nontrivial Finite Stabilizer on the Punctured Modular Torus -/

/-- The hyperelliptic involution stabilizes the punctured modular torus point in
`BorderedTeichmullerSpace 1 1 ![0]`. -/
theorem hyperellipticInvolutionAut_mem_stabilizer_puncturedModularTorus :
    (QuotientGroup.mk hyperellipticInvolutionAut : BorderedMappingClassGroup 1 1) ∈
      MulAction.stabilizer (BorderedMappingClassGroup 1 1) (α := BorderedTeichmullerSpace 1 1 ![0])
        (Quotient.mk (borderedTeichmullerSetoid 1 1 ![0]) puncturedModularTorus) := by
  let S : MarkedBorderedSurface 1 1 ![0] := puncturedModularTorus
  let M₀ : SL(2, ℤ) := ⟨!![1, 1; 1, 2], by decide⟩
  let N₀ : SL(2, ℤ) := ⟨!![1, -1; -1, 2], by decide⟩
  let M : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) M₀
  let N : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) N₀
  have hM : (M : PSL(2, ℝ)) = S.marking (Orientable.a 1 1 0) := by
    change (M : PSL(2, ℝ)) = (puncturedModularTorus.marking (Orientable.a 1 1 0) : PSL(2, ℝ))
    rw [puncturedModularTorus_a]
    exact (sl2zToPSL2R_apply M₀).symm
  have hN : (N : PSL(2, ℝ)) = S.marking (Orientable.b 1 1 0) := by
    change (N : PSL(2, ℝ)) = (puncturedModularTorus.marking (Orientable.b 1 1 0) : PSL(2, ℝ))
    rw [puncturedModularTorus_b]
    exact (sl2zToPSL2R_apply N₀).symm
  have htr : ((⁅M, N⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace < 2 := by
    have hcommZ : ((⁅M₀, N₀⁆ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = -2 := by
      change (M₀ * N₀ * M₀⁻¹ * N₀⁻¹ : SL(2, ℤ)).1.trace = -2
      have hAinv : M₀⁻¹ = ⟨!![2, -1; -1, 1], by decide⟩ := inv_eq_of_mul_eq_one_right
        (Subtype.ext (by decide))
      have hBinv : N₀⁻¹ = ⟨!![2, 1; 1, 1], by decide⟩ := inv_eq_of_mul_eq_one_right
        (Subtype.ext (by decide))
      rw [hAinv, hBinv]
      decide
    have hcast : ((⁅M, N⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
        (((⁅M₀, N₀⁆ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by
      have hmap : (⁅M, N⁆ : SL(2, ℝ)) =
          Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ⁅M₀, N₀⁆ := by
        simp [M, N, commutatorElement_def, map_mul, map_inv]
      rw [hmap, Matrix.trace, Fin.sum_univ_two, Matrix.trace, Fin.sum_univ_two]
      push_cast
      rfl
    rw [hcast, hcommZ]
    norm_num
  exact hyperelliptic_mem_stabilizer_of_trace_lt_two S hM hN htr

/-- The punctured modular torus has nontrivial finite stabilizer
`1 < Nat.card (MulAction.stabilizer (BorderedMappingClassGroup 1 1) _)`. -/
theorem one_lt_natCard_stabilizer_puncturedModularTorus :
    1 < Nat.card (MulAction.stabilizer (BorderedMappingClassGroup 1 1)
      (α := BorderedTeichmullerSpace 1 1 ![0])
      (Quotient.mk (borderedTeichmullerSetoid 1 1 ![0]) puncturedModularTorus)) := by
  let Y : BorderedTeichmullerSpace 1 1 ![0] :=
    Quotient.mk (borderedTeichmullerSetoid 1 1 ![0]) puncturedModularTorus
  have hmem : (QuotientGroup.mk hyperellipticInvolutionAut : BorderedMappingClassGroup 1 1) ∈
      MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y :=
    hyperellipticInvolutionAut_mem_stabilizer_puncturedModularTorus
  have : Finite (MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y) :=
    finite_stabilizer_borderedMappingClassGroup_one_one Y
  by_contra hle
  have hle1 : Nat.card (MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y) ≤ 1 :=
    Nat.le_of_not_lt hle
  have hpos : 0 < Nat.card (MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y) :=
    Nat.card_pos
  have h1 : Nat.card (MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y) = 1 := by omega
  have hsub : Subsingleton (MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y) :=
    (Nat.card_eq_one_iff_unique.mp h1).1
  have heq : (⟨1, one_mem _⟩ : MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y) =
      ⟨QuotientGroup.mk hyperellipticInvolutionAut, hmem⟩ := Subsingleton.elim _ _
  exact hyperellipticInvolutionAut_ne_one (congrArg Subtype.val heq).symm

example : ∃ (L : Fin 1 → ℝ) (Y : BorderedTeichmullerSpace 1 1 L)
    (δ : BorderedMappingClassGroup 1 1),
    δ ≠ 1 ∧ δ ∈ MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y ∧
      1 < Nat.card (MulAction.stabilizer (BorderedMappingClassGroup 1 1) Y) :=
  ⟨![0], (Quotient.mk (borderedTeichmullerSetoid 1 1 ![0]) puncturedModularTorus :
      BorderedTeichmullerSpace 1 1 ![0]),
    QuotientGroup.mk hyperellipticInvolutionAut, hyperellipticInvolutionAut_ne_one,
    hyperellipticInvolutionAut_mem_stabilizer_puncturedModularTorus,
    one_lt_natCard_stabilizer_puncturedModularTorus⟩

end PaperLib.WeilPetersson
