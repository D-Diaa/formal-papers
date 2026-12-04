module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs

import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.GroupTheory.FreeGroup.Reduce
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Trivial Stabilizer on the Three-Holed Sphere `BorderedTeichmullerSpace 0 3 L`

Establishes under standard Lean axioms that every point of `BorderedTeichmullerSpace 0 3 L`
has trivial stabilizer in `BorderedMappingClassGroup 0 3`, so the orbifold stabilizer factor
`1 / |Stab(Y)|` in `orbifoldOrbitPushforward` equals `1` identically on `ℳ_{0, 3}(L)`.

## Main definitions

None (operates on `WeilPetersson.BorderedTeichmullerSpace 0 3 L` and
`WeilPetersson.BorderedMappingClassGroup 0 3`).

## Main results

* `PaperLib.WeilPetersson.stabilizer_borderedMappingClassGroup_zero_three_eq_bot`: triviality of
  every point stabilizer in `BorderedMappingClassGroup 0 3`.
* `PaperLib.WeilPetersson.natCard_stabilizer_borderedMappingClassGroup_zero_three`:
  `|Stab(Y)| = 1` for every `Y : BorderedTeichmullerSpace 0 3 L`.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49,
  Princeton University Press, 2012, §2.1 & §4.2, ISBN 978-0-691-14794-9.
* S. A. Wolpert, *The Fenchel–Nielsen deformation*, Ann. of Math. (2) 115 (1982), 501–528.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric MulAction Set TopologicalSpace Topology
  UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti.SurfaceGroup TauCeti.UpperHalfPlane WeilPetersson
open scoped ENNReal MatrixGroups

namespace PaperLib.WeilPetersson

private def orientableZeroThreeEquivFreeGroupTwo : Orientable 0 3 ≃* FreeGroup (Fin 2) where
  toFun := Orientable.lift Fin.elim0 Fin.elim0
    ![FreeGroup.of 0, FreeGroup.of 1, (FreeGroup.of 0 * FreeGroup.of 1)⁻¹] (by
      rw [orientableWord_def, List.ofFn_zero, List.prod_nil, one_mul, List.ofFn_succ,
        List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp)
  invFun := FreeGroup.lift ![Orientable.peripheral 0 3 0, Orientable.peripheral 0 3 1]
  left_inv x := by
    refine DFunLike.congr_fun (Orientable.hom_ext
      (f := (FreeGroup.lift ![Orientable.peripheral 0 3 0, Orientable.peripheral 0 3 1]).comp
        (Orientable.lift Fin.elim0 Fin.elim0
          ![FreeGroup.of 0, FreeGroup.of 1, (FreeGroup.of 0 * FreeGroup.of 1)⁻¹] _))
      (f' := MonoidHom.id (Orientable 0 3))
      (fun i ↦ i.elim0) (fun i ↦ i.elim0) fun j ↦ ?_) x
    have hrel := Orientable.orientableWord_a_b_peripheral 0 3
    rw [orientableWord_def, List.ofFn_zero, List.prod_nil, one_mul, List.ofFn_succ,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_cons, List.prod_nil, mul_one] at hrel
    fin_cases j
    · simp
    · simp
    · rw [MonoidHom.comp_apply, MonoidHom.id_apply, Orientable.lift_peripheral]
      change FreeGroup.lift ![Orientable.peripheral 0 3 0, Orientable.peripheral 0 3 1]
        (FreeGroup.of 0 * FreeGroup.of 1)⁻¹ = Orientable.peripheral 0 3 2
      rw [map_inv, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hrel)).symm
  right_inv x := by
    refine DFunLike.congr_fun (FreeGroup.ext_hom
      ((Orientable.lift Fin.elim0 Fin.elim0
        ![FreeGroup.of 0, FreeGroup.of 1, (FreeGroup.of 0 * FreeGroup.of 1)⁻¹] _).comp
        (FreeGroup.lift ![Orientable.peripheral 0 3 0, Orientable.peripheral 0 3 1]))
      (MonoidHom.id _) fun i ↦ ?_) x
    fin_cases i <;> simp
  map_mul' := map_mul _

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

private lemma isReduced_cons_append_invRev {L : List (Fin 2 × Bool)}
    (hL : FreeGroup.IsReduced L) (hne : L ≠ [])
    (hhead : ∀ b, L.head? ≠ some (0, b)) (hlast : ∀ b, L.getLast? ≠ some (1, b)) :
    FreeGroup.IsCyclicallyReduced
      ([(0, true)] ++ L ++ [(1, true)] ++ FreeGroup.invRev L) := by
  obtain ⟨c, t, hLct⟩ : ∃ c t, L = c :: t := by
    cases L with
    | nil => exact absurd rfl hne
    | cons c t => exact ⟨c, t, rfl⟩
  obtain ⟨u, d, hLud⟩ : ∃ u d, L = u ++ [d] := by
    rcases List.eq_nil_or_concat L with rfl | ⟨u, d, h⟩
    · exact absurd rfl hne
    · exact ⟨u, d, h.trans List.concat_eq_append⟩
  have h1 : FreeGroup.IsReduced ([(0, true)] ++ L) := by
    rw [hLct, List.singleton_append]
    have hc0 : c.1 ≠ 0 := fun h0 ↦ hhead c.2 (by simp [hLct, ← h0])
    exact List.IsChain.cons_cons (fun h ↦ absurd h.symm hc0) (hLct ▸ hL)
  have hL1 : FreeGroup.IsReduced (L ++ [(1, true)]) := by
    have hrev : FreeGroup.IsReduced (FreeGroup.invRev (L ++ [(1, true)])) := by
      rw [FreeGroup.invRev_append, hLud, FreeGroup.invRev_append]
      have hd1 : d.1 ≠ 1 := fun h1' ↦ hlast d.2 (by simp [hLud, ← h1'])
      have h1d : FreeGroup.invRev ([(1, true)] : List (Fin 2 × Bool)) = [(1, false)] := rfl
      have hdd : FreeGroup.invRev ([d] : List (Fin 2 × Bool)) = [(d.1, !d.2)] := rfl
      rw [h1d, hdd, List.singleton_append, List.singleton_append]
      refine List.IsChain.cons_cons (fun h ↦ absurd h.symm hd1) ?_
      rw [← List.singleton_append, ← hdd, ← FreeGroup.invRev_append, ← hLud]
      exact FreeGroup.isReduced_invRev.mpr hL
    exact FreeGroup.isReduced_invRev.mp hrev
  have h1L1 : FreeGroup.IsReduced ([(0, true)] ++ L ++ [(1, true)]) := by
    rw [List.append_assoc]
    exact FreeGroup.IsReduced.append_overlap h1 hL1 hne
  have h1inv : FreeGroup.IsReduced ([(1, true)] ++ FreeGroup.invRev L) := by
    rw [hLud, FreeGroup.invRev_append]
    have hd1 : d.1 ≠ 1 := fun h1' ↦ hlast d.2 (by simp [hLud, ← h1'])
    have hdd : FreeGroup.invRev ([d] : List (Fin 2 × Bool)) = [(d.1, !d.2)] := rfl
    rw [hdd, List.singleton_append, List.singleton_append]
    refine List.IsChain.cons_cons (fun h ↦ absurd h.symm hd1) ?_
    rw [← List.singleton_append, ← hdd, ← FreeGroup.invRev_append, ← hLud]
    exact FreeGroup.isReduced_invRev.mpr hL
  have hfull : FreeGroup.IsReduced ([(0, true)] ++ L ++ [(1, true)] ++ FreeGroup.invRev L) := by
    have hL1' : FreeGroup.IsReduced (([(0, true)] ++ L) ++ [(1, true)] ++ FreeGroup.invRev L) :=
      FreeGroup.IsReduced.append_overlap h1L1 h1inv (List.cons_ne_nil _ _)
    simpa [List.append_assoc] using hL1'
  refine ⟨hfull, fun a ha b hb heq ↦ ?_⟩
  have hb' : b = (0, true) := by
    rw [List.append_assoc, List.append_assoc, List.singleton_append] at hb
    simpa using (Option.mem_def.mp hb).symm
  have hc0 : c.1 ≠ 0 := fun h0 ↦ hhead c.2 (by simp [hLct, ← h0])
  have ha' : a = (c.1, !c.2) := by
    have hinv_ct : FreeGroup.invRev L = FreeGroup.invRev t ++ [(c.1, !c.2)] := by
      rw [hLct, FreeGroup.invRev_cons]; rfl
    have hgl : ([(0, true)] ++ L ++ [(1, true)] ++ FreeGroup.invRev L).getLast? =
        some (c.1, !c.2) := by
      rw [hinv_ct, List.getLast?_append_of_ne_nil _
          (List.append_ne_nil_of_right_ne_nil _ (by simp)),
        List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
    rw [hgl, Option.mem_def, Option.some.injEq] at ha
    exact ha.symm
  subst hb' ha'
  exact absurd heq hc0

private lemma exists_conj_of_freeGroupTwo_pure_aux :
    ∀ (n : ℕ) (φ : MulAut (FreeGroup (Fin 2))) (u v w : FreeGroup (Fin 2)),
      (u⁻¹ * v).toWord.length ≤ n →
      φ (FreeGroup.of 0) = u * FreeGroup.of 0 * u⁻¹ →
      φ (FreeGroup.of 1) = v * FreeGroup.of 1 * v⁻¹ →
      φ (FreeGroup.of 0 * FreeGroup.of 1) = w * (FreeGroup.of 0 * FreeGroup.of 1) * w⁻¹ →
      ∃ z : FreeGroup (Fin 2), φ = MulAut.conj z
  | n, φ, u, v, w, hlen, h0, h1, h01 => by
    let φ' : MulAut (FreeGroup (Fin 2)) := MulAut.conj u⁻¹ * φ
    let v' : FreeGroup (Fin 2) := u⁻¹ * v
    let w' : FreeGroup (Fin 2) := u⁻¹ * w
    have h0' : φ' (FreeGroup.of 0) = FreeGroup.of 0 := by
      simp [φ', h0, mul_assoc]
    have h1' : φ' (FreeGroup.of 1) = v' * FreeGroup.of 1 * v'⁻¹ := by
      simp [φ', v', h1, mul_assoc]
    have h01' : FreeGroup.of 0 * v' * FreeGroup.of 1 * v'⁻¹ =
        w' * (FreeGroup.of 0 * FreeGroup.of 1) * w'⁻¹ := by
      have hm := congrArg (MulAut.conj u⁻¹) h01
      simp only [MulAut.conj_apply, map_mul] at hm
      rw [h0, h1] at hm
      simpa [v', w', mul_assoc] using hm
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
      have hlen' : v'.toWord.length ≤ m + 1 := hlen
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
        refine exists_conj_of_freeGroupTwo_pure_aux m φ (u * c) v w hc_len ?_ h1 h01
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
          refine exists_conj_of_freeGroupTwo_pure_aux m φ u (v * d⁻¹) w hd_len h0 ?_ h01
          calc
            φ (FreeGroup.of 1) = v * FreeGroup.of 1 * v⁻¹ := h1
            _ = v * (d⁻¹ * FreeGroup.of 1 * d) * v⁻¹ := by rw [hd_conj]
            _ = (v * d⁻¹) * FreeGroup.of 1 * (v * d⁻¹)⁻¹ := by group
        · have hcyc := isReduced_cons_append_invRev FreeGroup.isReduced_toWord hnil
            (fun b hb ↦ hhd0 ⟨b, hb⟩) (fun b hb ↦ htl1 ⟨b, hb⟩)
          let W := [(0, true)] ++ v'.toWord ++ [(1, true)] ++ FreeGroup.invRev v'.toWord
          have hW_eq : FreeGroup.mk W = FreeGroup.of 0 * v' * FreeGroup.of 1 * v'⁻¹ := by
            simp only [W, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, ← FreeGroup.inv_mk]
            simp [FreeGroup.of, mul_assoc]
          have hW_word : (FreeGroup.mk W).toWord = W := by
            rw [FreeGroup.toWord_mk, hcyc.isReduced.reduce_eq]
          have hxy_cyc : FreeGroup.IsCyclicallyReduced
              ([(0, true), (1, true)] : List (Fin 2 × Bool)) :=
            ⟨List.IsChain.cons_cons (by decide) (List.IsChain.singleton _), by simp⟩
          have hxy_word : (FreeGroup.of 0 * FreeGroup.of 1 : FreeGroup (Fin 2)).toWord =
              [(0, true), (1, true)] := by
            rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, FreeGroup.toWord_of]
            decide
          have hlen_cyc := length_reduceCyclically_eq_of_isConj (hW_eq.trans h01')
          rw [hW_word, reduceCyclically_eq_self hcyc, hxy_word,
            reduceCyclically_eq_self hxy_cyc] at hlen_cyc
          have hWlen : W.length = 2 + 2 * v'.toWord.length := by
            simp only [W, List.length_append, List.length_singleton, FreeGroup.invRev_length]
            omega
          have hpos : 0 < v'.toWord.length := List.length_pos_iff_ne_nil.mpr hnil
          rw [hWlen] at hlen_cyc
          simp only [List.length_cons, List.length_nil] at hlen_cyc
          omega

private lemma exists_conj_of_pure_zeroThree_true {ψ : MulAut (Orientable 0 3)}
    (h0 : ∃ a : Orientable 0 3, ψ (Orientable.peripheral 0 3 0) =
      a * Orientable.peripheral 0 3 0 * a⁻¹)
    (h1 : ∃ b : Orientable 0 3, ψ (Orientable.peripheral 0 3 1) =
      b * Orientable.peripheral 0 3 1 * b⁻¹)
    (h2 : ∃ c : Orientable 0 3, ψ (Orientable.peripheral 0 3 2) =
      c * Orientable.peripheral 0 3 2 * c⁻¹) :
    ∃ z : Orientable 0 3, ψ = MulAut.conj z := by
  let e := orientableZeroThreeEquivFreeGroupTwo
  let φ : MulAut (FreeGroup (Fin 2)) := (e.symm.trans ψ).trans e
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  obtain ⟨c, hc⟩ := h2
  have h0' : φ (FreeGroup.of 0) = e a * FreeGroup.of 0 * (e a)⁻¹ := by
    have h0e : e.symm (FreeGroup.of 0) = Orientable.peripheral 0 3 0 := by
      dsimp only [e, orientableZeroThreeEquivFreeGroupTwo]
      change FreeGroup.lift ![Orientable.peripheral 0 3 0, Orientable.peripheral 0 3 1]
        (FreeGroup.of 0) = _
      simp
    have he0 : e (Orientable.peripheral 0 3 0) = FreeGroup.of 0 := by
      simpa [e] using congrArg e h0e.symm
    change e (ψ (e.symm (FreeGroup.of 0))) = _
    rw [h0e, ha, map_mul, map_mul, map_inv, he0]
  have h1' : φ (FreeGroup.of 1) = e b * FreeGroup.of 1 * (e b)⁻¹ := by
    have h1e : e.symm (FreeGroup.of 1) = Orientable.peripheral 0 3 1 := by
      dsimp only [e, orientableZeroThreeEquivFreeGroupTwo]
      change FreeGroup.lift ![Orientable.peripheral 0 3 0, Orientable.peripheral 0 3 1]
        (FreeGroup.of 1) = _
      simp
    have he1 : e (Orientable.peripheral 0 3 1) = FreeGroup.of 1 := by
      simpa [e] using congrArg e h1e.symm
    change e (ψ (e.symm (FreeGroup.of 1))) = _
    rw [h1e, hb, map_mul, map_mul, map_inv, he1]
  have h01' : φ (FreeGroup.of 0 * FreeGroup.of 1) =
      e c * (FreeGroup.of 0 * FreeGroup.of 1) * (e c)⁻¹ := by
    have hp2 : Orientable.peripheral 0 3 0 * Orientable.peripheral 0 3 1 =
        (Orientable.peripheral 0 3 2)⁻¹ := by
      have hrel := Orientable.orientableWord_a_b_peripheral 0 3
      rw [orientableWord_def, List.ofFn_zero, List.prod_nil, one_mul, List.ofFn_succ,
        List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
        List.prod_cons, List.prod_nil, mul_one] at hrel
      exact eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hrel)
    have h2e : e.symm (FreeGroup.of 0 * FreeGroup.of 1) = (Orientable.peripheral 0 3 2)⁻¹ := by
      rw [map_mul, ← hp2]
      dsimp only [e, orientableZeroThreeEquivFreeGroupTwo]
      change FreeGroup.lift _ (FreeGroup.of 0) * FreeGroup.lift _ (FreeGroup.of 1) = _
      simp
    have hep2 : e (Orientable.peripheral 0 3 2) = (FreeGroup.of 0 * FreeGroup.of 1)⁻¹ := by
      dsimp only [e, orientableZeroThreeEquivFreeGroupTwo]
      change Orientable.lift _ _ _ _ (Orientable.peripheral 0 3 2) = _
      simp
    change e (ψ (e.symm (FreeGroup.of 0 * FreeGroup.of 1))) = _
    rw [h2e, map_inv, hc]
    simp only [map_mul, map_inv, hep2, inv_inv, mul_inv_rev]
    group
  obtain ⟨z, hz⟩ := exists_conj_of_freeGroupTwo_pure_aux
    ((e a)⁻¹ * e b).toWord.length φ (e a) (e b) (e c) le_rfl h0' h1' h01'
  refine ⟨e.symm z, ?_⟩
  ext x
  have hx := congrArg e.symm (DFunLike.congr_fun hz (e x))
  simpa [φ, MulAut.conj_apply] using hx

private def revZeroThreeMulAut : MulAut (Orientable 0 3) :=
  let p0 := Orientable.peripheral 0 3 0
  let p1 := Orientable.peripheral 0 3 1
  let p2 := Orientable.peripheral 0 3 2
  have hrel : p0 * p1 * p2 = 1 := by
    have h := Orientable.orientableWord_a_b_peripheral 0 3
    rw [orientableWord_def, List.ofFn_zero, List.prod_nil, one_mul, List.ofFn_succ,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_cons, List.prod_nil, mul_one] at h
    simpa [p0, p1, p2, mul_assoc] using h
  have hw : orientableWord Fin.elim0 Fin.elim0 ![p0⁻¹, p1⁻¹, p0⁻¹ * p2⁻¹ * p0] = 1 := by
    rw [orientableWord_def, List.ofFn_zero, List.prod_nil, one_mul, List.ofFn_succ,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_cons, List.prod_nil, mul_one]
    have hp2 : p2⁻¹ = p0 * p1 := (eq_inv_of_mul_eq_one_left hrel).symm
    change p0⁻¹ * (p1⁻¹ * (p0⁻¹ * p2⁻¹ * p0)) = 1
    rw [hp2]; group
  let f : Orientable 0 3 →* Orientable 0 3 :=
    Orientable.lift Fin.elim0 Fin.elim0 ![p0⁻¹, p1⁻¹, p0⁻¹ * p2⁻¹ * p0] hw
  have hf_inv : f.comp f = MonoidHom.id _ := by
    refine Orientable.hom_ext (f := f.comp f) (f' := MonoidHom.id _)
      (fun i ↦ i.elim0) (fun i ↦ i.elim0) fun j ↦ ?_
    fin_cases j
    · simp [f, p0]
    · simp [f, p1]
    · rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      have hf0 : f p0 = p0⁻¹ := by dsimp only [f]; rw [Orientable.lift_peripheral]; rfl
      have hf2 : f p2 = p0⁻¹ * p2⁻¹ * p0 := by
        dsimp only [f]; rw [Orientable.lift_peripheral]; rfl
      change f (f p2) = p2
      rw [hf2, map_mul, map_mul, map_inv, map_inv, hf0, hf2]
      group
  { toFun := f
    invFun := f
    left_inv := fun x ↦ DFunLike.congr_fun hf_inv x
    right_inv := fun x ↦ DFunLike.congr_fun hf_inv x
    map_mul' := f.map_mul }

private lemma revZeroThreeMulAut_peripheral_zero :
    revZeroThreeMulAut (Orientable.peripheral 0 3 0) = (Orientable.peripheral 0 3 0)⁻¹ := by
  change Orientable.lift _ _ _ _ (Orientable.peripheral 0 3 0) = _
  simp

private lemma revZeroThreeMulAut_peripheral_one :
    revZeroThreeMulAut (Orientable.peripheral 0 3 1) = (Orientable.peripheral 0 3 1)⁻¹ := by
  change Orientable.lift _ _ _ _ (Orientable.peripheral 0 3 1) = _
  simp

private lemma revZeroThreeMulAut_peripheral_two :
    revZeroThreeMulAut (Orientable.peripheral 0 3 2) =
      (Orientable.peripheral 0 3 0)⁻¹ * (Orientable.peripheral 0 3 2)⁻¹ *
        Orientable.peripheral 0 3 0 := by
  change Orientable.lift _ _ _ _ (Orientable.peripheral 0 3 2) = _
  simp [mul_assoc]

private def revZeroThreeAut : pureBorderedAutSubgroup 0 3 :=
  ⟨revZeroThreeMulAut, mem_pureBorderedAutSubgroup_iff.mpr ⟨false, fun i ↦ by
    fin_cases i
    · exact ⟨1, by simpa using revZeroThreeMulAut_peripheral_zero⟩
    · exact ⟨1, by simpa using revZeroThreeMulAut_peripheral_one⟩
    · exact ⟨(Orientable.peripheral 0 3 0)⁻¹, by simpa using revZeroThreeMulAut_peripheral_two⟩⟩⟩

private lemma not_conj_inv_of_isParabolic {A κ : PSL(2, ℝ)}
    (hpar : IsParabolic A) (hconj : κ * A * κ⁻¹ = A⁻¹) : False := by
  obtain ⟨τ, x, hx, rfl⟩ := isParabolic_iff_exists_conj_upperRightHom.mp hpar
  let γ : PSL(2, ℝ) := τ⁻¹ * κ * τ
  have hγ : γ * upperRightHom x * γ⁻¹ = upperRightHom (-x) := by
    have hc := congrArg (fun g ↦ τ⁻¹ * g * τ) hconj
    have hinv : (τ * upperRightHom x * τ⁻¹)⁻¹ = τ * upperRightHom (-x) * τ⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, AddChar.map_neg_eq_inv]; group
    rw [hinv] at hc
    simpa [γ, mul_assoc] using hc
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective γ
  have hγ_mk : (M : PSL(2, ℝ)) * upperRightHom x * (M : PSL(2, ℝ))⁻¹ = upperRightHom (-x) :=
    hM.symm ▸ hγ
  rw [← hM] at hγ
  change (QuotientGroup.mk M : PSL(2, ℝ)) * _ * (QuotientGroup.mk M : PSL(2, ℝ))⁻¹ = _ at hγ
  rw [mul_inv_eq_iff_eq_mul, upperRightHom_apply, upperRightHom_apply, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, mk_eq_mk_iff] at hγ
  rcases hγ with h | h
  · have hm : (M : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.transvection 0 1 x =
        Matrix.transvection 0 1 (-x) * (M : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hc := congrArg (fun m : SL(2, ℝ) ↦ (m : Matrix (Fin 2) (Fin 2) ℝ)) h.symm
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hc
      exact hc
    have h00 : M 0 0 = M 0 0 + (-x) * M 1 0 := by
      simpa using congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ ↦ m 0 0) hm
    have h10 : M 1 0 = 0 := (mul_eq_zero.mp (by linarith : (-x) * M 1 0 = 0)).resolve_left
      (neg_ne_zero.mpr hx)
    have hsq := upperRightHom_injective ((mk_mul_upperRightHom_mul_inv M h10 x).symm.trans hγ_mk)
    have hpow : M 0 0 ^ 2 = -1 := mul_right_cancel₀ hx (by linear_combination hsq)
    nlinarith [sq_nonneg (M 0 0)]
  · have hm : Matrix.transvection (0 : Fin 2) (1 : Fin 2) (-x) * (M : Matrix (Fin 2) (Fin 2) ℝ) =
        -((M : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.transvection (0 : Fin 2) (1 : Fin 2) x) := by
      have hc := congrArg (fun m : SL(2, ℝ) ↦ (m : Matrix (Fin 2) (Fin 2) ℝ)) h
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.SpecialLinearGroup.coe_mul] at hc
      exact hc
    have htr := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ ↦
      (m * Matrix.adjugate (M : Matrix (Fin 2) (Fin 2) ℝ)).trace) hm
    simp only [Matrix.neg_mul, Matrix.trace_neg] at htr
    have hlhs : (Matrix.transvection (0 : Fin 2) (1 : Fin 2) (-x) * (M : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.adjugate (M : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 := by
      rw [mul_assoc, Matrix.mul_adjugate, M.det_coe, one_smul, mul_one]
      simp [Matrix.trace, Matrix.transvection]; norm_num
    have hrhs : (((M : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.transvection (0 : Fin 2) (1 : Fin 2) x) *
        Matrix.adjugate (M : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 := by
      rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.adjugate_mul, M.det_coe, one_smul, one_mul]
      simp [Matrix.trace, Matrix.transvection]; norm_num
    rw [hlhs, hrhs] at htr
    norm_num at htr

private lemma exists_elliptic_fixedPt_mem_pslAxis_of_conj_inv
    {A κ : PSL(2, ℝ)} (hpos : 0 < pslTranslationLength A) (hconj : κ * A * κ⁻¹ = A⁻¹) :
    ∃ (M_κ : SL(2, ℝ)) (h_ell : (mapGL ℝ M_κ).IsElliptic),
      (M_κ : PSL(2, ℝ)) = κ ∧
      let w := fixedPt (mapGL ℝ M_κ) h_ell
      κ • w = w ∧ w ∈ pslAxis A := by
  obtain ⟨M_A, rfl⟩ := QuotientGroup.mk_surjective A
  have htr : 2 < |(M_A : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    by_contra hle
    rcases lt_or_eq_of_le (le_of_not_gt hle) with hlt | heq
    · let gA : GL (Fin 2) ℝ := mapGL ℝ M_A
      have hell : gA.IsElliptic := (Matrix.isElliptic_iff_abs_trace_lt_two M_A.det_coe).2 hlt
      let w : ℍ := fixedPt gA hell
      have hw : (M_A : PSL(2, ℝ)) • w = w := by
        rw [pslMk_smul]
        exact (gl_smul_eq_self_iff_eq_fixedPt (by simp [gA]) hell).2 rfl
      have h0 : pslTranslationLength (M_A : PSL(2, ℝ)) ≤ 0 := by
        simpa [hw] using pslTranslationLength_le_dist (M_A : PSL(2, ℝ)) w
      linarith
    · rcases eq_one_or_isParabolic_of_trace_sq_eq_four
        (by rw [← sq_abs, heq]; norm_num : (M_A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 = 4) with
        h1 | hp
      · rw [h1, pslTranslationLength_one] at hpos; exact lt_irrefl 0 hpos
      · rw [pslTranslationLength_of_isParabolic hp] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨τ, s, hs, hA⟩ := exists_eq_conj_dilation_of_two_lt_abs_trace htr
  let h : PSL(2, ℝ) := τ⁻¹ * κ * τ
  have hhc : h * ↑(dilation s) * h⁻¹ = (↑(dilation s) : PSL(2, ℝ))⁻¹ := by
    have h1 := congrArg (fun g ↦ τ⁻¹ * g * τ) hconj
    rw [hA] at h1
    simpa [h, mul_assoc] using h1
  rcases exists_eq_dilation_or_antidiag_of_conj_dilation hs (Or.inr hhc) with
    ⟨t, ht⟩ | ⟨K, hK, h00, h11⟩
  · have hc : h * ↑(dilation s) * h⁻¹ = ↑(dilation s) := by
      rw [ht, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        dilation_inv, ← dilation_add, ← dilation_add]
      congr 2; ring
    have hd2 : (↑(dilation (2 * s)) : PSL(2, ℝ)) = 1 := by
      simpa [← QuotientGroup.mk_mul, ← dilation_add, two_mul] using
        mul_eq_one_iff_eq_inv.mpr (hc.symm.trans hhc)
    have hl := congrArg pslTranslationLength hd2
    rw [pslTranslationLength_dilation, pslTranslationLength_one, abs_eq_zero] at hl
    exact absurd (by linarith : s = 0) hs
  · let gK : GL (Fin 2) ℝ := mapGL ℝ K
    have hK_ell : gK.IsElliptic :=
      (Matrix.isElliptic_iff_abs_trace_lt_two K.det_coe).2
        (by simp [Matrix.trace, Fin.sum_univ_two, h00, h11])
    let z : ℍ := fixedPt gK hK_ell
    have hKz : K • z = z := (gl_smul_eq_self_iff_eq_fixedPt (by simp [gK]) hK_ell).2 rfl
    have hz_re : z.re = 0 := by
      have hdet : K 0 1 * K 1 0 = -1 := by
        have hd := K.det_coe
        rw [Matrix.det_fin_two, h00, h11, zero_mul, zero_sub] at hd
        linarith
      have hre_coe : ((K • z : ℍ) : ℂ).re = (z : ℂ).re := congrArg UpperHalfPlane.re hKz
      have hc : ((K • z : ℍ) : ℂ) = ((K 0 1 : ℂ)) / ((K 1 0 : ℂ) * (z : ℂ)) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]
        simp [h00, h11]
      have hre_calc : ((K • z : ℍ) : ℂ).re =
          -(K 0 1 ^ 2 / Complex.normSq (z : ℂ)) * (z : ℂ).re := by
        have hdiv : K 0 1 / K 1 0 = -K 0 1 ^ 2 := by
          have hk10 : K 1 0 ≠ 0 := right_ne_zero_of_mul_eq_one (by linarith : (-K 0 1) * K 1 0 = 1)
          rw [div_eq_iff hk10]
          linear_combination K 0 1 * hdet
        rw [hc, show (K 0 1 : ℂ) / ((K 1 0 : ℂ) * (z : ℂ)) =
            (((K 0 1 / K 1 0 : ℝ) : ℂ)) * (z : ℂ)⁻¹ by push_cast; ring,
          hdiv, Complex.re_ofReal_mul, Complex.inv_re]
        ring
      have hz_re' : (z : ℂ).re = 0 := by
        have hns : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr z.ne_zero
        have hpos_coeff : 0 < 1 + K 0 1 ^ 2 / Complex.normSq (z : ℂ) := by positivity
        have : -(K 0 1 ^ 2 / Complex.normSq (z : ℂ)) * (z : ℂ).re = (z : ℂ).re :=
          hre_calc.symm.trans hre_coe
        have hmul : (1 + K 0 1 ^ 2 / Complex.normSq (z : ℂ)) * (z : ℂ).re = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hpos_coeff.ne'
      exact hz_re'
    have hz_mem : z ∈ range (geodesicLine (1 : PSL(2, ℝ))) :=
      (mem_range_geodesicLine_iff 1 z).mpr (by simpa using hz_re)
    have hw_mem : τ • z ∈ pslAxis (M_A : PSL(2, ℝ)) := by
      rw [hA, pslAxis_conj_dilation τ hs]
      obtain ⟨t, ht⟩ := hz_mem
      exact ⟨t, by rw [← ht, smul_geodesicLine, mul_one]⟩
    obtain ⟨M_τ, rfl⟩ := QuotientGroup.mk_surjective τ
    let M_κ : SL(2, ℝ) := M_τ * K * M_τ⁻¹
    have hMk_eq :
        (M_κ : PSL(2, ℝ)) = (M_τ : PSL(2, ℝ)) * (K : PSL(2, ℝ)) * (M_τ : PSL(2, ℝ))⁻¹ := by
      dsimp only [M_κ]; rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    have hM_κ : (M_κ : PSL(2, ℝ)) = κ := by
      rw [hMk_eq, hK]
      simp [h, mul_assoc]
    have hM_κ_tr : (M_κ : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 := by
      dsimp only [M_κ]
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.trace_mul_comm, ← mul_assoc,
        Matrix.adjugate_mul, M_τ.det_coe, one_smul, one_mul]
      simp [Matrix.trace, Fin.sum_univ_two, h00, h11]
    have hM_κ_ell : (mapGL ℝ M_κ).IsElliptic :=
      (Matrix.isElliptic_iff_abs_trace_lt_two M_κ.det_coe).2 (by rw [hM_κ_tr]; norm_num)
    have hκ_fix : κ • ((M_τ : PSL(2, ℝ)) • z) = (M_τ : PSL(2, ℝ)) • z := by
      rw [← hM_κ, hMk_eq, mul_smul, mul_smul, inv_smul_smul, pslMk_smul, pslMk_smul, hKz,
        pslMk_smul]
    have hw_eq : (M_τ : PSL(2, ℝ)) • z = fixedPt (mapGL ℝ M_κ) hM_κ_ell := by
      rw [← hM_κ, pslMk_smul] at hκ_fix
      exact (gl_smul_eq_self_iff_eq_fixedPt (by simp) hM_κ_ell).1 hκ_fix
    exact ⟨M_κ, hM_κ_ell, hM_κ, hw_eq ▸ hκ_fix, hw_eq ▸ hw_mem⟩

/-- Every point of `BorderedTeichmullerSpace 0 3 L` has trivial stabilizer in
`BorderedMappingClassGroup 0 3`. -/
theorem stabilizer_borderedMappingClassGroup_zero_three_eq_bot {L : Fin 3 → ℝ}
    (Y : BorderedTeichmullerSpace 0 3 L) :
    MulAction.stabilizer (BorderedMappingClassGroup 0 3) Y = ⊥ := by
  induction Y using Quotient.inductionOn with | h S =>
  rw [eq_bot_iff]
  intro q hq
  rw [Subgroup.mem_bot]
  induction q using QuotientGroup.induction_on with | H ψ =>
  obtain ⟨s, hs⟩ := mem_pureBorderedAutSubgroup_iff.mp ψ.2
  cases s with
  | true =>
    simp only [↓reduceIte] at hs
    obtain ⟨z, hz⟩ := exists_conj_of_pure_zeroThree_true (hs 0) (hs 1) (hs 2)
    exact (QuotientGroup.eq_one_iff ψ).mpr ⟨z, hz.symm⟩
  | false =>
    exfalso
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    let ψ' : pureBorderedAutSubgroup 0 3 := revZeroThreeAut * ψ
    have hp0 : ∃ a : Orientable 0 3, ψ'.1 (Orientable.peripheral 0 3 0) =
        a * Orientable.peripheral 0 3 0 * a⁻¹ := by
      obtain ⟨h, hh⟩ := hs 0
      refine ⟨revZeroThreeAut.1 h, ?_⟩
      change revZeroThreeAut.1 (ψ.1 (Orientable.peripheral 0 3 0)) = _
      rw [hh, map_mul, map_mul, map_inv, map_inv]
      have hrev0 : revZeroThreeAut.1 (Orientable.peripheral 0 3 0) =
          (Orientable.peripheral 0 3 0)⁻¹ := revZeroThreeMulAut_peripheral_zero
      rw [hrev0, inv_inv]
    have hp1 : ∃ b : Orientable 0 3, ψ'.1 (Orientable.peripheral 0 3 1) =
        b * Orientable.peripheral 0 3 1 * b⁻¹ := by
      obtain ⟨h, hh⟩ := hs 1
      refine ⟨revZeroThreeAut.1 h, ?_⟩
      change revZeroThreeAut.1 (ψ.1 (Orientable.peripheral 0 3 1)) = _
      rw [hh, map_mul, map_mul, map_inv, map_inv]
      have hrev1 : revZeroThreeAut.1 (Orientable.peripheral 0 3 1) =
          (Orientable.peripheral 0 3 1)⁻¹ := revZeroThreeMulAut_peripheral_one
      rw [hrev1, inv_inv]
    have hp2 : ∃ c : Orientable 0 3, ψ'.1 (Orientable.peripheral 0 3 2) =
        c * Orientable.peripheral 0 3 2 * c⁻¹ := by
      obtain ⟨h, hh⟩ := hs 2
      refine ⟨revZeroThreeAut.1 h * (Orientable.peripheral 0 3 0)⁻¹, ?_⟩
      change revZeroThreeAut.1 (ψ.1 (Orientable.peripheral 0 3 2)) = _
      rw [hh, map_mul, map_mul, map_inv, map_inv]
      have hrev2 : revZeroThreeAut.1 (Orientable.peripheral 0 3 2) =
          (Orientable.peripheral 0 3 0)⁻¹ * (Orientable.peripheral 0 3 2)⁻¹ *
            Orientable.peripheral 0 3 0 := revZeroThreeMulAut_peripheral_two
      rw [hrev2]; group
    obtain ⟨z, hz⟩ := exists_conj_of_pure_zeroThree_true hp0 hp1 hp2
    have hψ'_one : (QuotientGroup.mk ψ' : BorderedMappingClassGroup 0 3) = 1 :=
      (QuotientGroup.eq_one_iff ψ').mpr ⟨z, hz.symm⟩
    have hrev_sq : revZeroThreeAut * revZeroThreeAut = 1 := by
      apply Subtype.ext; ext x
      exact (revZeroThreeMulAut.apply_symm_apply x)
    have hq_eq : (QuotientGroup.mk ψ : BorderedMappingClassGroup 0 3) =
        QuotientGroup.mk revZeroThreeAut := by
      have h1 : (QuotientGroup.mk revZeroThreeAut : BorderedMappingClassGroup 0 3) *
          QuotientGroup.mk ψ = 1 := by
        simpa [ψ', QuotientGroup.mk_mul] using hψ'_one
      have h2 : (QuotientGroup.mk revZeroThreeAut : BorderedMappingClassGroup 0 3) *
          QuotientGroup.mk revZeroThreeAut = 1 := by
        simpa [QuotientGroup.mk_mul] using
          congrArg (QuotientGroup.mk :
            pureBorderedAutSubgroup 0 3 → BorderedMappingClassGroup 0 3) hrev_sq
      calc
        QuotientGroup.mk ψ = (QuotientGroup.mk revZeroThreeAut)⁻¹ := eq_inv_of_mul_eq_one_right h1
        _ = QuotientGroup.mk revZeroThreeAut := (eq_inv_of_mul_eq_one_right h2).symm
    let Y₀ : BorderedTeichmullerSpace 0 3 L := Quotient.mk (borderedTeichmullerSetoid 0 3 L) S
    have hstab : (QuotientGroup.mk revZeroThreeAut : BorderedMappingClassGroup 0 3) • Y₀ = Y₀ := by
      rw [← hq_eq]; exact hq
    obtain ⟨σ, _, hm⟩ := Quotient.exact (s := borderedTeichmullerSetoid 0 3 L) hstab
    let A₀ : PSL(2, ℝ) := (S.marking (Orientable.peripheral 0 3 0)).1
    let A₁ : PSL(2, ℝ) := (S.marking (Orientable.peripheral 0 3 1)).1
    have hconj0 : σ⁻¹ * (S.marking (Orientable.peripheral 0 3 0)).1 * (σ⁻¹)⁻¹ =
        ((S.marking (Orientable.peripheral 0 3 0)).1)⁻¹ := by
      have h0 := hm (Orientable.peripheral 0 3 0)
      change A₀ = σ * (S.marking (revZeroThreeMulAut.symm (Orientable.peripheral 0 3 0))).1 * σ⁻¹
        at h0
      have hsym : revZeroThreeMulAut.symm (Orientable.peripheral 0 3 0) =
          (Orientable.peripheral 0 3 0)⁻¹ := by
        change revZeroThreeMulAut (Orientable.peripheral 0 3 0) = _
        exact revZeroThreeMulAut_peripheral_zero
      rw [hsym, map_inv, Subgroup.coe_inv] at h0
      have := congrArg (fun g ↦ σ⁻¹ * g * σ) h0
      simpa [A₀, mul_assoc] using this
    have hconj1 : σ⁻¹ * (S.marking (Orientable.peripheral 0 3 1)).1 * (σ⁻¹)⁻¹ =
        ((S.marking (Orientable.peripheral 0 3 1)).1)⁻¹ := by
      have h1 := hm (Orientable.peripheral 0 3 1)
      change A₁ = σ * (S.marking (revZeroThreeMulAut.symm (Orientable.peripheral 0 3 1))).1 * σ⁻¹
        at h1
      have hsym : revZeroThreeMulAut.symm (Orientable.peripheral 0 3 1) =
          (Orientable.peripheral 0 3 1)⁻¹ := by
        change revZeroThreeMulAut (Orientable.peripheral 0 3 1) = _
        exact revZeroThreeMulAut_peripheral_one
      rw [hsym, map_inv, Subgroup.coe_inv] at h1
      have := congrArg (fun g ↦ σ⁻¹ * g * σ) h1
      simpa [A₁, mul_assoc] using this
    rcases S.peripheral_type 0 with ⟨hL0, hl0, -⟩ | ⟨-, hpar0, -⟩
    · rcases S.peripheral_type 1 with ⟨hL1, hl1, -⟩ | ⟨-, hpar1, -⟩
      · obtain ⟨M₀, hell₀, hM₀, _, hax₀⟩ :=
          exists_elliptic_fixedPt_mem_pslAxis_of_conj_inv (hl0.symm ▸ hL0) hconj0
        obtain ⟨M₁, hell₁, _, hfix₁, hax₁⟩ :=
          exists_elliptic_fixedPt_mem_pslAxis_of_conj_inv (hl1.symm ▸ hL1) hconj1
        have heq_w : fixedPt (mapGL ℝ M₀) hell₀ = fixedPt (mapGL ℝ M₁) hell₁ := by
          have hsmul : (M₀ : PSL(2, ℝ)) • fixedPt (mapGL ℝ M₁) hell₁ =
              fixedPt (mapGL ℝ M₁) hell₁ := by
            rw [hM₀]; exact hfix₁
          rw [pslMk_smul] at hsmul
          exact ((gl_smul_eq_self_iff_eq_fixedPt (by simp) hell₀).1 hsmul).symm
        have hdisj := S.peripheral_axes_disjoint 0 1 (by decide) hL0 hL1 1
        exact Set.disjoint_left.mp hdisj
          ⟨fixedPt (mapGL ℝ M₀) hell₀, hax₀, by simp⟩ (heq_w ▸ hax₁)
      · exact not_conj_inv_of_isParabolic hpar1 hconj1
    · exact not_conj_inv_of_isParabolic hpar0 hconj0

/-- Every point `Y : BorderedTeichmullerSpace 0 3 L` has `|Stab(Y)| = 1` in
`BorderedMappingClassGroup 0 3`. -/
theorem natCard_stabilizer_borderedMappingClassGroup_zero_three {L : Fin 3 → ℝ}
    (Y : BorderedTeichmullerSpace 0 3 L) :
    Nat.card (MulAction.stabilizer (BorderedMappingClassGroup 0 3) Y) = 1 := by
  rw [stabilizer_borderedMappingClassGroup_zero_three_eq_bot Y]
  simp

end PaperLib.WeilPetersson
