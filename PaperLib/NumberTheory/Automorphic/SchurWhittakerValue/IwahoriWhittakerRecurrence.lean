/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DualJacobiTrudi
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Gindikin–Karpelevich Intertwining Factors and Shintani's Spherical Hecke Recurrence

Algebraic and combinatorial foundations for the explicit Casselman–Shalika formula on `GL_n`:
1. Single-root Gindikin–Karpelevich `c`-factors `gkRootFactor`, permutation inversions
   `permInversions`, simple reflections `simpleSwap`, left Weyl action `weylAct`, the intertwining
   product `gkIntertwiningFactor`, the rank-one Plancherel product, and the length-additive Weyl
   `1`-cocycle law `c_{w * s_i}(α) = c_w(s_i • α) * c_{s_i}(α)` when `w i.castSucc < w i.succ`.
2. Normalized torus Schur values `normalizedTorusSchur`, spherical Hecke–Pieri operators
   `pieriHeckeOp` and `horizHeckeOp`, and the Shintani–Bump Hecke eigenfunction theorem.
3. First-column stripping `dropFirstCol` and Shintani's unconditional double-induction uniqueness
   theorem over any commutative ring `R` under standard Lean axioms.
4. Borel modular coupling via `weylTwoRhoExponent` and `laurentSchur` in `whittakerTorusProfile`,
   Iwasawa modular cancellation in `torusHeckeOp`, uniqueness on all dominant `ℤ`-valued coweights,
   concrete witnesses over `ℤ`, `ℚ`, `ℂ`, and sharpness counterexamples.

## References
- T. Shintani (1976), *On an explicit formula for class-1 "Whittaker functions" on `GL_n` over
  `𝔓`-adic fields*, Proc. Japan Acad. **52**, 180–182.
- W. Casselman and J. Shalika (1980), *The unramified principal series of `𝔭`-adic groups II: The
  Whittaker function*, Compos. Math. **41**, 207–231.
- D. Bump (1997), *Automorphic Forms and Representations*, Cambridge University Press, §§4.6–4.7.

## Main declarations
`gkRootFactor`, `permInversions`, `simpleSwap`, `weylAct`, `gkIntertwiningFactor`,
`gkIntertwiningFactor_mul_simpleSwap`, `normalizedTorusSchur`, `pieriHeckeOp`, `horizHeckeOp`,
`IsMinusculeHeckeEigen`, `pieriHeckeOp_normalizedTorusSchur`, `horizHeckeOp_normalizedTorusSchur`,
`dropFirstCol`, `eq_mul_normalizedTorusSchur_of_isMinusculeHeckeEigen`,
`eq_normalizedTorusSchur_of_pieriHeckeOp`, `weylTwoRhoExponent`, `laurentSchur`,
`whittakerTorusProfile`, `torusHeckeOp`, `torusHeckeOp_whittakerTorusProfile`,
`eq_whittakerTorusProfile_of_torusHeckeOp`.
-/

public section
namespace PaperLib.Automorphic.IwahoriWhittakerRecurrence
open Finset MvPolynomial

/-! ### 1. Gindikin–Karpelevich Root Factors and the Weyl Intertwining Cocycle -/
section GindikinKarpelevich
variable {n : ℕ} {K : Type*} [Field K]

/-- The single-root Gindikin–Karpelevich `c`-factor `(1 - q⁻¹ x / y) / (1 - x / y)`. -/
@[expose] def gkRootFactor (qInv x y : K) : K := (1 - qInv * x / y) / (1 - x / y)

theorem gkRootFactor_eq_div_sub (qInv : K) {x y : K} (hxy : x ≠ y) (hy : y ≠ 0) :
    gkRootFactor qInv x y = (y - qInv * x) / (y - x) := by
  unfold gkRootFactor
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have h1 : 1 - x / y ≠ 0 := fun h0 => hxy ((div_eq_one_iff_eq hy).mp (sub_eq_zero.mp h0).symm)
  field_simp [hy, hyx, h1]

theorem gkRootFactor_mul_symm (qInv : K) {x y : K} (_hx : x ≠ 0) (_hy : y ≠ 0) (_hxy : x ≠ y) :
    gkRootFactor qInv x y * gkRootFactor qInv y x =
      ((1 - qInv * x / y) * (1 - qInv * y / x)) / ((1 - x / y) * (1 - y / x)) :=
  div_mul_div_comm _ _ _ _

theorem gkRootFactor_mul_symm_regular (qInv : K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) : gkRootFactor qInv x y * gkRootFactor qInv y x =
      ((y - qInv * x) * (x - qInv * y)) / ((y - x) * (x - y)) := by
  rw [gkRootFactor_eq_div_sub qInv hxy hy, gkRootFactor_eq_div_sub qInv hxy.symm hx,
    div_mul_div_comm]

/-- The inversion set `{(i, j) | i < j ∧ w j < w i}` of `w ∈ Perm (Fin n)`. -/
@[expose] def permInversions (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ w p.2 < w p.1

@[simp] theorem mem_permInversions {w : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ permInversions w ↔ p.1 < p.2 ∧ w p.2 < w p.1 := by simp [permInversions]

@[simp] theorem permInversions_one (n : ℕ) : permInversions (1 : Equiv.Perm (Fin n)) = ∅ := by
  ext ⟨a, b⟩
  simp only [mem_permInversions, Equiv.Perm.coe_one, id_eq, Finset.notMem_empty, iff_false, not_and]
  exact lt_asymm

/-- The `i`-th adjacent simple reflection `s_i = swap i.castSucc i.succ` in `Perm (Fin (n + 1))`. -/
@[expose] def simpleSwap (i : Fin n) : Equiv.Perm (Fin (n + 1)) := Equiv.swap i.castSucc i.succ

@[simp] theorem simpleSwap_mul_self (i : Fin n) : simpleSwap i * simpleSwap i = 1 := by
  ext x
  simp [simpleSwap]

@[simp] theorem symm_simpleSwap (i : Fin n) : (simpleSwap i).symm = simpleSwap i :=
  Equiv.symm_swap _ _

/-- Left Weyl group action `(w • v) j = v (w⁻¹ j)` on `Fin n`-tuples. -/
@[expose] def weylAct {α : Type*} (w : Equiv.Perm (Fin n)) (v : Fin n → α) : Fin n → α :=
  fun j => v (w.symm j)

@[simp] theorem weylAct_apply {α : Type*} (w : Equiv.Perm (Fin n)) (v : Fin n → α) (j : Fin n) :
    weylAct w v j = v (w.symm j) := rfl

@[simp] theorem weylAct_one {α : Type*} (v : Fin n → α) :
    weylAct (1 : Equiv.Perm (Fin n)) v = v := rfl

theorem weylAct_mul {α : Type*} (u w : Equiv.Perm (Fin n)) (v : Fin n → α) :
    weylAct (u * w) v = weylAct u (weylAct w v) :=
  funext fun _ => by simp [weylAct, Equiv.Perm.mul_def]

/-- Scoped `MulAction` instance for the left Weyl action on `Fin n → α`. -/
scoped instance instMulActionWeylAct {α : Type*} :
    MulAction (Equiv.Perm (Fin n)) (Fin n → α) where
  smul := weylAct
  one_smul := weylAct_one
  mul_smul := weylAct_mul

/-- Gindikin–Karpelevich intertwining factor `∏_{(i, j) ∈ Inv(w)} gkRootFactor qInv (α i) (α j)`. -/
@[expose] def gkIntertwiningFactor (qInv : K) (alpha : Fin n → K) (w : Equiv.Perm (Fin n)) : K :=
  ∏ p ∈ permInversions w, gkRootFactor qInv (alpha p.1) (alpha p.2)

@[simp] theorem gkIntertwiningFactor_one (qInv : K) (alpha : Fin n → K) :
    gkIntertwiningFactor qInv alpha 1 = 1 := by
  rw [gkIntertwiningFactor, permInversions_one, Finset.prod_empty]

private theorem simpleSwap_lt_of_ne (i : Fin n) {a b : Fin (n + 1)} (hab : a < b)
    (hne : (a, b) ≠ (i.castSucc, i.succ)) : simpleSwap i a < simpleSwap i b := by
  unfold simpleSwap
  have hadj : (i.succ : ℕ) = (i.castSucc : ℕ) + 1 := Fin.val_succ i
  have hab_v : (a : ℕ) < (b : ℕ) := hab
  rcases eq_or_ne a i.castSucc with rfl | ha0
  · have hb1 : b ≠ i.succ := fun hb => hne (Prod.ext rfl hb)
    have hbv : (b : ℕ) ≠ (i.succ : ℕ) := fun hv => hb1 (Fin.ext hv)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hab) hb1, Fin.lt_def]
    omega
  · rcases eq_or_ne a i.succ with rfl | ha1
    · have hb0 : b ≠ i.castSucc := fun hb => by
        have := congrArg Fin.val hb
        omega
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb0 (ne_of_gt hab), Fin.lt_def]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
      rcases eq_or_ne b i.castSucc with rfl | hb0
      · rw [Equiv.swap_apply_left, Fin.lt_def]
        omega
      · rcases eq_or_ne b i.succ with rfl | hb1
        · have hav : (a : ℕ) ≠ (i.castSucc : ℕ) := fun hv => ha0 (Fin.ext hv)
          rw [Equiv.swap_apply_right, Fin.lt_def]
          omega
        · rwa [Equiv.swap_apply_of_ne_of_ne hb0 hb1]

@[simp] theorem permInversions_simpleSwap (i : Fin n) :
    permInversions (simpleSwap i) = {(i.castSucc, i.succ)} := by
  ext ⟨a, b⟩
  rw [mem_permInversions, Finset.mem_singleton]
  refine ⟨fun ⟨hab, hinv⟩ => ?_, fun hpair => ?_⟩
  · by_contra hne
    exact lt_asymm hinv (simpleSwap_lt_of_ne i hab hne)
  · cases hpair
    simp [simpleSwap]

@[simp] theorem gkIntertwiningFactor_simpleSwap (qInv : K) (alpha : Fin (n + 1) → K) (i : Fin n) :
    gkIntertwiningFactor qInv alpha (simpleSwap i) =
      gkRootFactor qInv (alpha i.castSucc) (alpha i.succ) := by
  rw [gkIntertwiningFactor, permInversions_simpleSwap, Finset.prod_singleton]

theorem permInversions_revPerm (n : ℕ) : permInversions (Fin.revPerm : Equiv.Perm (Fin n)) =
    Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 := by
  ext ⟨a, b⟩
  simp [permInversions]

theorem gkIntertwiningFactor_revPerm (qInv : K) (alpha : Fin n → K) :
    gkIntertwiningFactor qInv alpha Fin.revPerm =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        gkRootFactor qInv (alpha p.1) (alpha p.2) := by
  rw [gkIntertwiningFactor, permInversions_revPerm]

theorem permInversions_mul_simpleSwap (w : Equiv.Perm (Fin (n + 1))) (i : Fin n)
    (hw : w i.castSucc < w i.succ) : permInversions (w * simpleSwap i) =
      insert (i.castSucc, i.succ) ((permInversions w).map
        (Equiv.prodCongr (simpleSwap i) (simpleSwap i)).toEmbedding) := by
  ext ⟨a, b⟩
  rw [mem_permInversions, Finset.mem_insert, Finset.mem_map]
  constructor
  · rintro ⟨hab, hwab⟩
    by_cases heq : (a, b) = (i.castSucc, i.succ)
    · exact Or.inl heq
    · refine Or.inr ⟨(simpleSwap i a, simpleSwap i b), mem_permInversions.mpr
        ⟨simpleSwap_lt_of_ne i hab heq, by simpa [Equiv.Perm.mul_apply] using hwab⟩, ?_⟩
      simp [simpleSwap]
  · rintro (heq | ⟨⟨c, d⟩, hcd, hmap⟩)
    · cases heq
      exact ⟨Fin.castSucc_lt_succ, by simpa [simpleSwap, Equiv.Perm.mul_apply] using hw⟩
    · rw [mem_permInversions] at hcd
      have hmap' : (simpleSwap i c, simpleSwap i d) = (a, b) := by simpa using hmap
      cases hmap'
      have hne : (c, d) ≠ (i.castSucc, i.succ) := fun hpair => by
        cases hpair
        exact lt_asymm hw hcd.2
      exact ⟨simpleSwap_lt_of_ne i hcd.1 hne,
        by simpa [simpleSwap, Equiv.Perm.mul_apply] using hcd.2⟩

private theorem pair_notMem_map_permInversions_simpleSwap (w : Equiv.Perm (Fin (n + 1)))
    (i : Fin n) : (i.castSucc, i.succ) ∉ (permInversions w).map
      (Equiv.prodCongr (simpleSwap i) (simpleSwap i)).toEmbedding := by
  rintro hmem
  rcases Finset.mem_map.mp hmem with ⟨⟨c, d⟩, hcd, heq⟩
  have hpair : (simpleSwap i c, simpleSwap i d) = (i.castSucc, i.succ) := by simpa using heq
  have hc : c = i.succ := by
    simpa [simpleSwap] using congrArg (simpleSwap i) (congrArg Prod.fst hpair)
  have hd : d = i.castSucc := by
    simpa [simpleSwap] using congrArg (simpleSwap i) (congrArg Prod.snd hpair)
  have hlt : c < d := (mem_permInversions.mp hcd).1
  rw [hc, hd] at hlt
  exact lt_asymm Fin.castSucc_lt_succ hlt

theorem card_permInversions_mul_simpleSwap (w : Equiv.Perm (Fin (n + 1))) (i : Fin n)
    (hw : w i.castSucc < w i.succ) :
    (permInversions (w * simpleSwap i)).card = (permInversions w).card + 1 := by
  rw [permInversions_mul_simpleSwap w i hw,
    Finset.card_insert_of_notMem (pair_notMem_map_permInversions_simpleSwap w i), Finset.card_map,
    Nat.add_comm]

/-- **Length-additive Weyl cocycle law**: `c_{w * s_i}(α) = c_w(s_i • α) * c_{s_i}(α)`. -/
theorem gkIntertwiningFactor_mul_simpleSwap (qInv : K) (alpha : Fin (n + 1) → K)
    (w : Equiv.Perm (Fin (n + 1))) (i : Fin n) (hw : w i.castSucc < w i.succ) :
    gkIntertwiningFactor qInv alpha (w * simpleSwap i) =
      gkIntertwiningFactor qInv (weylAct (simpleSwap i) alpha) w *
        gkIntertwiningFactor qInv alpha (simpleSwap i) := by
  rw [gkIntertwiningFactor, permInversions_mul_simpleSwap w i hw,
    Finset.prod_insert (pair_notMem_map_permInversions_simpleSwap w i), Finset.prod_map,
    gkIntertwiningFactor_simpleSwap, gkIntertwiningFactor, mul_comm]
  congr 1

theorem gkIntertwiningFactor_simpleSwap_descent (qInv : K) (alpha : Fin (n + 1) → K)
    (w : Equiv.Perm (Fin (n + 1))) (i : Fin n) (hw : w i.succ < w i.castSucc) :
    gkIntertwiningFactor qInv (weylAct (simpleSwap i) alpha) (simpleSwap i) *
        gkIntertwiningFactor qInv alpha w =
      (gkIntertwiningFactor qInv (weylAct (simpleSwap i) alpha) (simpleSwap i) *
          gkIntertwiningFactor qInv alpha (simpleSwap i)) *
        gkIntertwiningFactor qInv (weylAct (simpleSwap i) alpha) (w * simpleSwap i) := by
  have hws : (w * simpleSwap i) i.castSucc < (w * simpleSwap i) i.succ := by
    simpa [simpleSwap, Equiv.Perm.mul_apply] using hw
  have hdesc := gkIntertwiningFactor_mul_simpleSwap qInv alpha (w * simpleSwap i) i hws
  rw [show (w * simpleSwap i) * simpleSwap i = w by simp [mul_assoc]] at hdesc
  rw [hdesc]
  ring

theorem gkIntertwiningFactor_concrete_rat :
    gkIntertwiningFactor (1 / 3 : ℚ) ![2, 4, 8] (simpleSwap (0 : Fin 2)) = 5 / 3 ∧
      gkIntertwiningFactor (1 / 3 : ℚ) ![2, 4, 8] (simpleSwap (1 : Fin 2)) = 5 / 3 ∧
      gkIntertwiningFactor (1 / 3 : ℚ) ![2, 4, 8]
        (simpleSwap (0 : Fin 2) * simpleSwap (1 : Fin 2)) = 55 / 27 := by
  have hs0 : gkIntertwiningFactor (1 / 3 : ℚ) ![2, 4, 8] (simpleSwap (0 : Fin 2)) = 5 / 3 := by
    rw [gkIntertwiningFactor_simpleSwap, gkRootFactor]
    norm_num
  have hs1 : gkIntertwiningFactor (1 / 3 : ℚ) ![2, 4, 8] (simpleSwap (1 : Fin 2)) = 5 / 3 := by
    rw [gkIntertwiningFactor_simpleSwap, gkRootFactor]
    norm_num
  refine ⟨hs0, hs1, ?_⟩
  rw [gkIntertwiningFactor_mul_simpleSwap (1 / 3 : ℚ) ![2, 4, 8] (simpleSwap (0 : Fin 2)) 1
    (by
      rw [show simpleSwap (0 : Fin 2) (1 : Fin 2).castSucc = 0 from rfl,
        show simpleSwap (0 : Fin 2) (1 : Fin 2).succ = 2 from rfl]
      simp), hs1, gkIntertwiningFactor_simpleSwap, gkRootFactor]
  simp only [weylAct_apply, symm_simpleSwap]
  change ((1 - 1 / 3 * (2 : ℚ) / 8) / (1 - 2 / 8)) * (5 / 3) = 55 / 27
  norm_num

theorem gkIntertwiningFactor_concrete_complex :
    gkIntertwiningFactor (1 / 5 : ℂ) ![Complex.I, -Complex.I] (simpleSwap (0 : Fin 1)) = 3 / 5 ∧
      gkRootFactor (1 / 5 : ℂ) Complex.I (-Complex.I) *
        gkRootFactor (1 / 5 : ℂ) (-Complex.I) Complex.I = 9 / 25 := by
  have hneg (z : ℂ) (hz : z ≠ 0) : gkRootFactor (1 / 5 : ℂ) z (-z) = 3 / 5 := by
    have hne : z ≠ -z := fun h => hz (by linear_combination h / 2)
    rw [gkRootFactor_eq_div_sub (1 / 5 : ℂ) hne (neg_ne_zero.mpr hz),
      show -z - 1 / 5 * z = (-6 / 5) * z by ring, show -z - z = -2 * z by ring,
      mul_div_mul_right _ _ hz]
    norm_num
  have hroot := hneg Complex.I Complex.I_ne_zero
  have hroot2 : gkRootFactor (1 / 5 : ℂ) (-Complex.I) Complex.I = 3 / 5 := by
    simpa using hneg (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
  refine ⟨by
    rw [gkIntertwiningFactor_simpleSwap]
    exact hroot, by
    rw [hroot, hroot2]
    norm_num⟩

theorem gkIntertwiningFactor_cocycle_sharpness_rat :
    let s := simpleSwap (0 : Fin 1)
    gkIntertwiningFactor (1 / 3 : ℚ) (weylAct s ![1, 2]) s ≠ 0 ∧
      gkIntertwiningFactor (1 / 3 : ℚ) ![1, 2] s ≠ 0 ∧
      gkIntertwiningFactor (1 / 3 : ℚ) ![1, 2] (s * s) ≠
        gkIntertwiningFactor (1 / 3 : ℚ) (weylAct s ![1, 2]) s *
          gkIntertwiningFactor (1 / 3 : ℚ) ![1, 2] s := by
  dsimp only
  have h1 : gkIntertwiningFactor (1 / 3 : ℚ)
      (weylAct (simpleSwap (0 : Fin 1)) ![1, 2]) (simpleSwap (0 : Fin 1)) = -1 / 3 := by
    rw [gkIntertwiningFactor_simpleSwap, gkRootFactor]
    simp only [weylAct_apply, symm_simpleSwap]
    change (1 - 1 / 3 * (2 : ℚ) / 1) / (1 - 2 / 1) = -1 / 3
    norm_num
  have h2 : gkIntertwiningFactor (1 / 3 : ℚ) ![1, 2] (simpleSwap (0 : Fin 1)) = 5 / 3 := by
    rw [gkIntertwiningFactor_simpleSwap, gkRootFactor]
    norm_num
  rw [h1, h2, simpleSwap_mul_self, gkIntertwiningFactor_one]
  norm_num
end GindikinKarpelevich

/-! ### 2. Spherical Hecke–Pieri Operators and the Shintani–Bump Eigenfunction Theorem -/
section HeckePieri
variable {n : ℕ} {R : Type*} [CommRing R]

private theorem filter_decPred_eq {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    @Finset.filter α P (Classical.decPred P) Finset.univ = Finset.univ.filter P :=
  Finset.ext fun _ => by simp

/-- Normalized torus Schur profile `F_α(μ)` supported on Young diagrams with at most `n` rows. -/
@[expose] noncomputable def normalizedTorusSchur (alpha : Fin n → R) (μ : YoungDiagram) : R :=
  if μ.colLen 0 ≤ n then MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n R μ) else 0

theorem normalizedTorusSchur_eq_eval (alpha : Fin n → R) (μ : YoungDiagram) :
    normalizedTorusSchur alpha μ = MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n R μ) := by
  unfold normalizedTorusSchur
  split_ifs with h
  · rfl
  · rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (Nat.lt_of_not_le h), map_zero]

@[simp] theorem normalizedTorusSchur_bot (alpha : Fin n → R) :
    normalizedTorusSchur alpha (⊥ : YoungDiagram) = 1 := by
  rw [normalizedTorusSchur_eq_eval, TauCeti.diagramSchurPoly_bot, map_one]

theorem normalizedTorusSchur_of_lt_colLen (alpha : Fin n → R) {μ : YoungDiagram}
    (hμ : n < μ.colLen 0) : normalizedTorusSchur alpha μ = 0 := by
  rw [normalizedTorusSchur_eq_eval, TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hμ, map_zero]

@[simp] theorem normalizedTorusSchur_weylAct (w : Equiv.Perm (Fin n)) (alpha : Fin n → R)
    (μ : YoungDiagram) :
    normalizedTorusSchur (weylAct w alpha) μ = normalizedTorusSchur alpha μ := by
  rw [normalizedTorusSchur_eq_eval, normalizedTorusSchur_eq_eval]
  exact (MvPolynomial.eval_rename w.symm alpha _).symm.trans
    (by rw [TauCeti.isSymmetric_diagramSchurPoly n R μ w.symm])

theorem normalizedTorusSchur_fullColumns {c : ℕ} (alpha : Fin n → R) {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n) (hrow : ∀ j < n, ν.rowLen j = μ.rowLen j + c) :
    normalizedTorusSchur alpha ν = (∏ i : Fin n, alpha i) ^ c * normalizedTorusSchur alpha μ := by
  rw [normalizedTorusSchur_eq_eval, normalizedTorusSchur_eq_eval,
    TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add R hμ hν hrow]
  simp [map_mul, map_pow, map_prod]

/-- Elementary (minuscule) spherical Hecke–Pieri operator summing over vertical `r`-strips. -/
@[expose] noncomputable def pieriHeckeOp (r : ℕ) (F : YoungDiagram → R) (ν : YoungDiagram) : R :=
  ∑ μ ∈ @Finset.filter ((ν.card + r).Partition)
      (fun μ => (YoungDiagram.ofPartition μ).IsVerticalStrip ν)
      (Classical.decPred _) Finset.univ, F (YoungDiagram.ofPartition μ)

/-- Complete-homogeneous spherical Hecke–Pieri operator summing over horizontal `r`-strips. -/
@[expose] noncomputable def horizHeckeOp (r : ℕ) (F : YoungDiagram → R) (ν : YoungDiagram) : R :=
  ∑ μ ∈ @Finset.filter ((ν.card + r).Partition)
      (fun μ => (YoungDiagram.ofPartition μ).InterlacedBy ν)
      (Classical.decPred _) Finset.univ, F (YoungDiagram.ofPartition μ)

@[simp] theorem pieriHeckeOp_zero (F : YoungDiagram → R) (ν : YoungDiagram) :
    pieriHeckeOp 0 F ν = F ν := by
  classical
  unfold pieriHeckeOp
  rw [filter_decPred_eq]
  have huniq : (Finset.univ : Finset (ν.card + 0).Partition).filter
      (fun μ => (YoungDiagram.ofPartition μ).IsVerticalStrip ν) =
      {ν.toPartition (Nat.add_zero ν.card).symm} := by
    ext μ
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, hstrip⟩ => ?_, fun h => ?_⟩
    · have hcard : (YoungDiagram.ofPartition μ).card = ν.card := by
        rw [YoungDiagram.card_ofPartition, Nat.add_zero]
      have heq : YoungDiagram.ofPartition μ = ν := Finset.ext_iff.mp
        (Finset.eq_of_subset_of_card_le hstrip.le (le_of_eq hcard)).symm |> fun h => by
          ext c
          exact h c
      exact YoungDiagram.ofPartition_injective
        (heq.trans (YoungDiagram.ofPartition_toPartition _).symm)
    · subst h
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.isVerticalStrip_iff]
      exact fun _ => ⟨le_rfl, Nat.le_succ _⟩
  rw [huniq, Finset.sum_singleton, YoungDiagram.ofPartition_toPartition]

theorem pieriHeckeOp_add (r : ℕ) (F G : YoungDiagram → R) (ν : YoungDiagram) :
    pieriHeckeOp r (fun μ => F μ + G μ) ν = pieriHeckeOp r F ν + pieriHeckeOp r G ν :=
  Finset.sum_add_distrib

theorem pieriHeckeOp_smul (r : ℕ) (c : R) (F : YoungDiagram → R) (ν : YoungDiagram) :
    pieriHeckeOp r (fun μ => c * F μ) ν = c * pieriHeckeOp r F ν := (Finset.mul_sum _ _ _).symm

/-- **Shintani–Bump Elementary Hecke–Pieri Eigenfunction Theorem**. -/
theorem pieriHeckeOp_normalizedTorusSchur (alpha : Fin n → R) (r : ℕ) (ν : YoungDiagram) :
    pieriHeckeOp r (normalizedTorusSchur alpha) ν =
      MvPolynomial.eval alpha (MvPolynomial.esymm (Fin n) R r) * normalizedTorusSchur alpha ν := by
  classical
  unfold pieriHeckeOp
  have hp := congrArg (eval alpha) (TauCeti.esymm_mul_diagramSchurPoly (R := R) (N := n) ν r)
  rw [map_mul, map_sum] at hp
  rw [filter_decPred_eq, normalizedTorusSchur_eq_eval, hp]
  exact Finset.sum_congr rfl fun _ _ => normalizedTorusSchur_eq_eval alpha _

/-- **Shintani–Bump Complete-Homogeneous Hecke–Pieri Eigenfunction Theorem**. -/
theorem horizHeckeOp_normalizedTorusSchur (alpha : Fin n → R) (r : ℕ) (ν : YoungDiagram) :
    horizHeckeOp r (normalizedTorusSchur alpha) ν =
      MvPolynomial.eval alpha (MvPolynomial.hsymm (Fin n) R r) * normalizedTorusSchur alpha ν := by
  classical
  unfold horizHeckeOp
  have hp := congrArg (eval alpha) (TauCeti.hsymm_mul_diagramSchurPoly (R := R) (N := n) ν r)
  rw [map_mul, map_sum] at hp
  rw [filter_decPred_eq, normalizedTorusSchur_eq_eval, hp]
  exact Finset.sum_congr rfl fun _ _ => normalizedTorusSchur_eq_eval alpha _

/-- Rank-`n` spherical minuscule Hecke eigenfunctions with Satake parameter `alpha`. -/
@[expose] def IsMinusculeHeckeEigen (n : ℕ) (alpha : Fin n → R) (F : YoungDiagram → R) : Prop :=
  (∀ μ : YoungDiagram, n < μ.colLen 0 → F μ = 0) ∧
    ∀ r : ℕ, 1 ≤ r → r ≤ n → ∀ ν : YoungDiagram,
      pieriHeckeOp r F ν = MvPolynomial.eval alpha (MvPolynomial.esymm (Fin n) R r) * F ν

theorem isMinusculeHeckeEigen_normalizedTorusSchur (alpha : Fin n → R) :
    IsMinusculeHeckeEigen n alpha (normalizedTorusSchur alpha) :=
  ⟨fun _ hμ => normalizedTorusSchur_of_lt_colLen alpha hμ,
    fun r _ _ ν => pieriHeckeOp_normalizedTorusSchur alpha r ν⟩

theorem isMinusculeHeckeEigen_zero (alpha : Fin n → R) :
    IsMinusculeHeckeEigen n alpha (fun _ => 0) := by
  refine ⟨fun _ _ => rfl, fun r _ _ ν => ?_⟩
  unfold pieriHeckeOp
  simp

theorem isMinusculeHeckeEigen_smul (alpha : Fin n → R) (c : R) {F : YoungDiagram → R}
    (hF : IsMinusculeHeckeEigen n alpha F) :
    IsMinusculeHeckeEigen n alpha (fun μ => c * F μ) :=
  ⟨fun μ hμ => by simp [hF.1 μ hμ],
    fun r hr1 hrn ν => by rw [pieriHeckeOp_smul, hF.2 r hr1 hrn ν, mul_left_comm]⟩

/-! ### 3. First-Column Stripping and Shintani's Inductive Uniqueness Theorem -/

private theorem eq_bot_of_card_eq_zero {μ : YoungDiagram} (h : μ.card = 0) :
    μ = (⊥ : YoungDiagram) := by
  refine YoungDiagram.rowLen_injective (funext fun i => ?_)
  rw [YoungDiagram.rowLen_bot]
  by_contra hne
  have hmem : (i, 0) ∈ μ.cells :=
    (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))
  rw [Finset.card_eq_zero.mp h] at hmem
  exact Finset.notMem_empty _ hmem

private theorem colLen_zero_pos_of_card_pos {μ : YoungDiagram} (h : 0 < μ.card) :
    1 ≤ μ.colLen 0 := by
  by_contra hle
  have hc : μ.card = 0 := by
    rw [YoungDiagram.card_eq_sum_range_rowLen μ (by omega : μ.colLen 0 ≤ 0), Finset.range_zero,
      Finset.sum_empty]
  omega

/-- Young diagram obtained from `μ` (within `n` rows) by removing its first column. -/
@[expose] def dropFirstCol (n : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin n => μ.rowLen i - 1)
    (show Antitone (fun i : Fin n => μ.rowLen i - 1) from
      fun _ _ hij => Nat.sub_le_sub_right (μ.rowLen_anti _ _ hij) 1)

theorem rowLen_dropFirstCol {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (i : ℕ) :
    (dropFirstCol n μ).rowLen i = μ.rowLen i - 1 := by
  unfold dropFirstCol
  by_cases hi : i < n
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans (Nat.not_lt.mp hi))]

theorem isVerticalStrip_dropFirstCol {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    μ.IsVerticalStrip (dropFirstCol n μ) := by
  rw [YoungDiagram.isVerticalStrip_iff]
  intro i
  rw [rowLen_dropFirstCol hμ i]
  omega

theorem colLen_dropFirstCol_le {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    (dropFirstCol n μ).colLen 0 ≤ μ.colLen 0 :=
  YoungDiagram.colLen_le_of_le (isVerticalStrip_dropFirstCol hμ).le 0

private theorem rowLen_eq_dropFirstCol_add_one {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    {i : ℕ} (hi : i < μ.colLen 0) : μ.rowLen i = (dropFirstCol n μ).rowLen i + 1 := by
  have hpos := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
  rw [rowLen_dropFirstCol hμ i]
  omega

theorem card_dropFirstCol_add_colLen {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    (dropFirstCol n μ).card + μ.colLen 0 = μ.card := by
  rw [YoungDiagram.card_eq_sum_range_rowLen μ le_rfl,
    YoungDiagram.card_eq_sum_range_rowLen (dropFirstCol n μ) (colLen_dropFirstCol_le hμ)]
  have hcongr : ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i =
      ∑ i ∈ Finset.range (μ.colLen 0), ((dropFirstCol n μ).rowLen i + 1) :=
    Finset.sum_congr rfl fun _ hi => rowLen_eq_dropFirstCol_add_one hμ (Finset.mem_range.mp hi)
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

theorem card_dropFirstCol_lt {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (hpos : 0 < μ.card) :
    (dropFirstCol n μ).card < μ.card := by
  have h1 := colLen_zero_pos_of_card_pos hpos
  have hcard := card_dropFirstCol_add_colLen hμ
  omega

theorem eq_of_isVerticalStrip_dropFirstCol_of_colLen_le {μ μ' : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (hstrip : μ'.IsVerticalStrip (dropFirstCol n μ))
    (hcard : μ'.card = (dropFirstCol n μ).card + μ.colLen 0)
    (hcol : μ'.colLen 0 ≤ μ.colLen 0) : μ' = μ := by
  set r := μ.colLen 0
  set ν := dropFirstCol n μ
  have hsum : ∑ i ∈ Finset.range r, μ'.rowLen i = ∑ i ∈ Finset.range r, (ν.rowLen i + 1) := by
    rw [← YoungDiagram.card_eq_sum_range_rowLen μ' hcol, hcard, Finset.sum_add_distrib,
      ← YoungDiagram.card_eq_sum_range_rowLen ν (colLen_dropFirstCol_le hμ),
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have heq_lt := (Finset.sum_eq_sum_iff_of_le (fun i _ => hstrip.rowLen_le_succ i)).mp hsum
  refine YoungDiagram.rowLen_injective (funext fun i => ?_)
  by_cases hi : i < r
  · rw [heq_lt i (Finset.mem_range.mpr hi), rowLen_eq_dropFirstCol_add_one hμ hi]
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans (Nat.not_lt.mp hi)),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hi)]

theorem colLen_lt_of_isVerticalStrip_dropFirstCol_ne {μ μ' : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (hstrip : μ'.IsVerticalStrip (dropFirstCol n μ))
    (hcard : μ'.card = (dropFirstCol n μ).card + μ.colLen 0) (hne : μ' ≠ μ) :
    μ.colLen 0 < μ'.colLen 0 := by
  by_contra hnot
  exact hne (eq_of_isVerticalStrip_dropFirstCol_of_colLen_le hμ hstrip hcard (Nat.not_lt.mp hnot))

/-- **One-dimensionality of the spherical Hecke eigenspace (Shintani 1976 and Bump §4.6)** over any
commutative ring `R` with zero invertibility or regularity assumptions on `alpha`. -/
theorem eq_mul_normalizedTorusSchur_of_isMinusculeHeckeEigen {alpha : Fin n → R}
    {F : YoungDiagram → R} (hF : IsMinusculeHeckeEigen n alpha F) (μ : YoungDiagram) :
    F μ = F (⊥ : YoungDiagram) * normalizedTorusSchur alpha μ := by
  classical
  set G : YoungDiagram → R := fun τ => F (⊥ : YoungDiagram) * normalizedTorusSchur alpha τ
  have hG : IsMinusculeHeckeEigen n alpha G :=
    isMinusculeHeckeEigen_smul alpha (F ⊥) (isMinusculeHeckeEigen_normalizedTorusSchur alpha)
  suffices hmain : ∀ d k : ℕ, ∀ τ : YoungDiagram, τ.card = d → n - τ.colLen 0 = k → F τ = G τ from
    hmain μ.card (n - μ.colLen 0) μ rfl rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih_d =>
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih_k =>
      intro τ hcard hk
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · rw [eq_bot_of_card_eq_zero hcard]
        simp [G]
      · by_cases hτn : τ.colLen 0 ≤ n
        · set r := τ.colLen 0
          set ν := dropFirstCol n τ
          have hr1 : 1 ≤ r := colLen_zero_pos_of_card_pos (hcard ▸ hd_pos)
          have hν_add : ν.card + r = τ.card := card_dropFirstCol_add_colLen hτn
          have hν_lt : ν.card < d := by
            have := card_dropFirstCol_lt hτn (hcard ▸ hd_pos)
            omega
          have hFν : F ν = G ν := ih_d ν.card hν_lt (n - ν.colLen 0) ν rfl rfl
          set S := @Finset.filter ((ν.card + r).Partition)
            (fun p => (YoungDiagram.ofPartition p).IsVerticalStrip ν)
            (Classical.decPred _) Finset.univ
          set p₀ : (ν.card + r).Partition := τ.toPartition hν_add.symm
          have hp₀_mem : p₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [YoungDiagram.ofPartition_toPartition]
            exact isVerticalStrip_dropFirstCol hτn⟩
          have hsplit (H : YoungDiagram → R) : pieriHeckeOp r H ν =
              H τ + ∑ p ∈ S.erase p₀, H (YoungDiagram.ofPartition p) := by
            unfold pieriHeckeOp
            rw [← Finset.add_sum_erase S (fun p => H (YoungDiagram.ofPartition p)) hp₀_mem]
            simp [p₀]
          have hrem : ∑ p ∈ S.erase p₀, F (YoungDiagram.ofPartition p) =
              ∑ p ∈ S.erase p₀, G (YoungDiagram.ofPartition p) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp_ne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
            have hp_strip := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
            set τ' := YoungDiagram.ofPartition p
            have hτ'_ne : τ' ≠ τ := fun heq => hp_ne (YoungDiagram.ofPartition_injective <| by
              change τ' = YoungDiagram.ofPartition p₀
              rw [heq, YoungDiagram.ofPartition_toPartition])
            have hr_lt := colLen_lt_of_isVerticalStrip_dropFirstCol_ne hτn hp_strip
              (YoungDiagram.card_ofPartition p) hτ'_ne
            by_cases hτ'n : τ'.colLen 0 ≤ n
            · exact ih_k (n - τ'.colLen 0) (by omega) τ'
                ((YoungDiagram.card_ofPartition p).trans (hν_add.trans hcard)) rfl
            · rw [hF.1 τ' (Nat.lt_of_not_le hτ'n), hG.1 τ' (Nat.lt_of_not_le hτ'n)]
          have heigen : pieriHeckeOp r F ν = pieriHeckeOp r G ν := by
            rw [hF.2 r hr1 hτn ν, hG.2 r hr1 hτn ν, hFν]
          rw [hsplit F, hsplit G, hrem] at heigen
          exact add_right_cancel heigen
        · rw [hF.1 τ (Nat.lt_of_not_le hτn), hG.1 τ (Nat.lt_of_not_le hτn)]

theorem eq_normalizedTorusSchur_of_isMinusculeHeckeEigen {alpha : Fin n → R}
    {F : YoungDiagram → R} (hbot : F (⊥ : YoungDiagram) = 1)
    (hF : IsMinusculeHeckeEigen n alpha F) (μ : YoungDiagram) :
    F μ = normalizedTorusSchur alpha μ := by
  rw [eq_mul_normalizedTorusSchur_of_isMinusculeHeckeEigen hF μ, hbot, one_mul]

theorem eq_normalizedTorusSchur_of_pieriHeckeOp {alpha : Fin n → R} {F : YoungDiagram → R}
    (hbot : F (⊥ : YoungDiagram) = 1) (hsupp : ∀ μ : YoungDiagram, n < μ.colLen 0 → F μ = 0)
    (heigen : ∀ r : ℕ, 1 ≤ r → r ≤ n → ∀ ν : YoungDiagram,
      pieriHeckeOp r F ν = MvPolynomial.eval alpha (MvPolynomial.esymm (Fin n) R r) * F ν) :
    F = normalizedTorusSchur alpha :=
  funext (eq_normalizedTorusSchur_of_isMinusculeHeckeEigen hbot ⟨hsupp, heigen⟩)

end HeckePieri

/-! ### 4. Borel Modular Coupling, Dominant Coweight Uniqueness, and Sharpness -/

section TorusWhittaker
variable {n : ℕ} {R : Type*} [CommRing R]

/-- The Weyl `2ρ`-pairing `∑_{i=0}^{n-1} (n - 1 - 2 i) λ_i` governing `δ_B^{1/2}(ϖ^λ)`. -/
@[expose] def weylTwoRhoExponent (lam : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * lam i

@[simp] theorem weylTwoRhoExponent_zero (n : ℕ) : weylTwoRhoExponent (0 : Fin n → ℤ) = 0 := by
  simp [weylTwoRhoExponent]

theorem weylTwoRhoExponent_add (lam₁ lam₂ : Fin n → ℤ) :
    weylTwoRhoExponent (fun i => lam₁ i + lam₂ i) =
      weylTwoRhoExponent lam₁ + weylTwoRhoExponent lam₂ := by
  unfold weylTwoRhoExponent
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem weylTwoRhoExponent_eq_sum_lt (lam : Fin n → ℤ) :
    weylTwoRhoExponent lam =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (lam p.1 - lam p.2) := by
  have hIoi (i : Fin n) : (Finset.univ.filter fun j : Fin n => i < j) = Finset.Ioi i :=
    Finset.ext fun _ => by simp
  have hIio (i : Fin n) : (Finset.univ.filter fun k : Fin n => k < i) = Finset.Iio i :=
    Finset.ext fun _ => by simp
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), lam p.1) =
      ∑ i : Fin n, (((Finset.Ioi i).card : ℕ) : ℤ) * lam i := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => by simp [Finset.sum_ite, hIoi i]
  have h2 : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), lam p.2) =
      ∑ i : Fin n, (((Finset.Iio i).card : ℕ) : ℤ) * lam i := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp [Finset.sum_ite, hIio i]
  rw [h1, h2, ← Finset.sum_sub_distrib, weylTwoRhoExponent]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.card_Ioi, Fin.card_Iio, show ((n - 1 - (i : ℕ) : ℕ) : ℤ) = (n : ℤ) - 1 - (i : ℤ) from by
    have := i.isLt
    omega]
  ring

@[simp] theorem weylTwoRhoExponent_const (c : ℤ) :
    weylTwoRhoExponent (fun _ : Fin n => c) = 0 := by
  rw [weylTwoRhoExponent_eq_sum_lt]
  simp

theorem weylTwoRhoExponent_nonneg_of_antitone {lam : Fin n → ℤ} (hlam : Antitone lam) :
    0 ≤ weylTwoRhoExponent lam := by
  rw [weylTwoRhoExponent_eq_sum_lt]
  exact Finset.sum_nonneg fun _ hp => sub_nonneg.mpr (hlam (le_of_lt (Finset.mem_filter.mp hp).2))

/-- Minimum entry `lam_{n-1}` of a dominant coweight `lam : Fin n → ℤ` (`0` when `n = 0`). -/
@[expose] def minCoweightEntry (lam : Fin n → ℤ) : ℤ :=
  if hn : 0 < n then lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ else 0

theorem minCoweightEntry_le_of_antitone {lam : Fin n → ℤ} (hlam : Antitone lam) (i : Fin n) :
    minCoweightEntry lam ≤ lam i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [minCoweightEntry, hn, ↓reduceDIte]
  exact hlam (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))

theorem antitone_natAbs_sub {lam : Fin n → ℤ} (hlam : Antitone lam) (m : ℤ)
    (hm : ∀ i : Fin n, m ≤ lam i) :
    Antitone (fun i : Fin n => (lam i - m).natAbs) := fun i j hij => by
  have hi : 0 ≤ lam i - m := sub_nonneg.mpr (hm i)
  have hj : 0 ≤ lam j - m := sub_nonneg.mpr (hm j)
  have hle : lam j - m ≤ lam i - m := sub_le_sub_right (hlam hij) m
  exact Int.ofNat_le.mp (by rwa [Int.natAbs_of_nonneg hj, Int.natAbs_of_nonneg hi])

private theorem antitone_add_const_iff (lam : Fin n → ℤ) (k : ℤ) :
    Antitone (fun i => lam i + k) ↔ Antitone lam :=
  ⟨fun h _ _ hij => le_of_add_le_add_right (h hij), fun h _ _ hij => add_le_add_left (h hij) k⟩

/-- Young diagram of shifted row lengths `lam i - minCoweightEntry lam` for dominant `lam`. -/
@[expose] def coweightDiagram (lam : Fin n → ℤ) (hlam : Antitone lam) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin n => (lam i - minCoweightEntry lam).natAbs)
    (antitone_natAbs_sub hlam (minCoweightEntry lam) (minCoweightEntry_le_of_antitone hlam))

@[simp] theorem coe_rowLen_coweightDiagram {lam : Fin n → ℤ} (hlam : Antitone lam) (i : Fin n) :
    (((coweightDiagram lam hlam).rowLen i : ℕ) : ℤ) = lam i - minCoweightEntry lam := by
  rw [coweightDiagram, YoungDiagram.rowLen_ofRowLensFin]
  exact Int.natAbs_of_nonneg (sub_nonneg.mpr (minCoweightEntry_le_of_antitone hlam i))

theorem colLen_coweightDiagram_le {lam : Fin n → ℤ} (hlam : Antitone lam) :
    (coweightDiagram lam hlam).colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le _ _

private theorem val_prod_units {ι : Type*} (s : Finset ι) (f : ι → Rˣ) :
    (((∏ i ∈ s, f i : Rˣ)) : R) = ∏ i ∈ s, (f i : R) := by simp

private theorem val_zpow_mul_neg (u : Rˣ) (e : ℤ) :
    ((u ^ e : Rˣ) : R) * ((u ^ (-e) : Rˣ) : R) = 1 := by
  rw [zpow_neg]
  exact Units.mul_inv (u ^ e)

private theorem ofRowLensFin_coe_rowLen {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    (hanti : Antitone (fun i : Fin n => (μ.rowLen i : ℤ))) :
    YoungDiagram.ofRowLensFin (fun i : Fin n => ((μ.rowLen i : ℤ) - 0).natAbs)
      (antitone_natAbs_sub hanti 0 (fun _ => Nat.cast_nonneg _)) = μ := by
  refine YoungDiagram.rowLen_injective (funext fun j => ?_)
  by_cases hj : j < n
  · simpa using YoungDiagram.rowLen_ofRowLensFin
      (fun i : Fin n => ((μ.rowLen i : ℤ) - 0).natAbs)
      (antitone_natAbs_sub hanti 0 (fun _ => Nat.cast_nonneg _)) ⟨j, hj⟩
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hj),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans (Nat.not_lt.mp hj))]

/-- Laurent Schur character `s_λ(α)` on `lam : Fin n → ℤ` for invertible Satake parameters. -/
@[expose] noncomputable def laurentSchur (alpha : Fin n → Rˣ) (lam : Fin n → ℤ) : R :=
  if hlam : Antitone lam then
    (((∏ i : Fin n, alpha i) ^ minCoweightEntry lam : Rˣ) : R) *
      normalizedTorusSchur (fun i => (alpha i : R)) (coweightDiagram lam hlam)
  else 0

/-- **Shift invariance of `laurentSchur`** across arbitrary lower bounds `m ≤ lam i`. -/
theorem laurentSchur_eq_zpow_mul_of_le (alpha : Fin n → Rˣ) {lam : Fin n → ℤ} (hlam : Antitone lam)
    (m : ℤ) (hm : ∀ i : Fin n, m ≤ lam i) : laurentSchur alpha lam =
      (((∏ i : Fin n, alpha i) ^ m : Rˣ) : R) *
        normalizedTorusSchur (fun i => (alpha i : R))
          (YoungDiagram.ofRowLensFin (fun i : Fin n => (lam i - m).natAbs)
            (antitone_natAbs_sub hlam m hm)) := by
  simp only [laurentSchur, hlam, ↓reduceDIte]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hprod : (∏ i : Fin 0, alpha i) = 1 := Finset.prod_empty
    rw [hprod, one_zpow, one_zpow, Units.val_one, one_mul, one_mul, coweightDiagram]
    congr 2
    exact Subsingleton.elim _ _
  · set m₀ := minCoweightEntry lam
    have hm_le_m₀ : m ≤ m₀ := by
      simpa [m₀, minCoweightEntry, hn] using hm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    set c : ℕ := (m₀ - m).natAbs
    have hc_coe : (c : ℤ) = m₀ - m := Int.natAbs_of_nonneg (sub_nonneg.mpr hm_le_m₀)
    set ν₀ := YoungDiagram.ofRowLensFin (fun i : Fin n => (lam i - m).natAbs)
      (antitone_natAbs_sub hlam m hm)
    have hrow : ∀ j < n, ν₀.rowLen j = (coweightDiagram lam hlam).rowLen j + c := fun j hj => by
      have hν : ((ν₀.rowLen j : ℕ) : ℤ) = lam ⟨j, hj⟩ - m := by
        change ((ν₀.rowLen (⟨j, hj⟩ : Fin n) : ℕ) : ℤ) = lam ⟨j, hj⟩ - m
        rw [YoungDiagram.rowLen_ofRowLensFin]
        exact Int.natAbs_of_nonneg (sub_nonneg.mpr (hm ⟨j, hj⟩))
      have hμ := coe_rowLen_coweightDiagram hlam ⟨j, hj⟩
      have heq_int : ((ν₀.rowLen j : ℕ) : ℤ) =
          (((coweightDiagram lam hlam).rowLen j + c : ℕ) : ℤ) := by
        rw [Nat.cast_add, hν, hμ, hc_coe]
        ring
      exact Int.ofNat.inj heq_int
    rw [normalizedTorusSchur_fullColumns (fun i => (alpha i : R))
      (colLen_coweightDiagram_le hlam) (YoungDiagram.colLen_zero_ofRowLensFin_le _ _) hrow,
      ← mul_assoc]
    congr 1
    rw [show (∏ i : Fin n, (alpha i : R)) ^ c = (((∏ i : Fin n, alpha i) ^ (c : ℤ) : Rˣ) : R) by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, val_prod_units], ← Units.val_mul, ← zpow_add]
    congr 2
    omega

theorem laurentSchur_coe_rowLen (alpha : Fin n → Rˣ) {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    laurentSchur alpha (fun i : Fin n => (μ.rowLen i : ℤ)) =
      normalizedTorusSchur (fun i => (alpha i : R)) μ := by
  have hanti : Antitone (fun i : Fin n => (μ.rowLen i : ℤ)) := fun i j hij =>
    Int.ofNat_le.mpr (μ.rowLen_anti i j hij)
  rw [laurentSchur_eq_zpow_mul_of_le alpha hanti 0 (fun _ => Nat.cast_nonneg _),
    zpow_zero, Units.val_one, one_mul, ofRowLensFin_coe_rowLen hμ hanti]

@[simp] theorem laurentSchur_zero (alpha : Fin n → Rˣ) : laurentSchur alpha 0 = 1 := by
  have h0 : (0 : Fin n → ℤ) = fun i : Fin n => (((⊥ : YoungDiagram).rowLen i : ℕ) : ℤ) :=
    funext fun _ => by simp
  have hle : (⊥ : YoungDiagram).colLen 0 ≤ n := by simp
  rw [h0, laurentSchur_coe_rowLen alpha hle, normalizedTorusSchur_bot]

theorem laurentSchur_add_const (alpha : Fin n → Rˣ) (lam : Fin n → ℤ) (k : ℤ) :
    laurentSchur alpha (fun i => lam i + k) =
      (((∏ i : Fin n, alpha i) ^ k : Rˣ) : R) * laurentSchur alpha lam := by
  by_cases hlam : Antitone lam
  · have hlamk : Antitone (fun i => lam i + k) := (antitone_add_const_iff lam k).mpr hlam
    set m := minCoweightEntry lam
    have hmk : ∀ i : Fin n, m + k ≤ lam i + k := fun i =>
      add_le_add_left (minCoweightEntry_le_of_antitone hlam i) k
    rw [laurentSchur_eq_zpow_mul_of_le alpha hlamk (m + k) hmk]
    simp only [laurentSchur, hlam, ↓reduceDIte, coweightDiagram]
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_comm k m]
    congr 3
    funext i
    exact congrArg Int.natAbs (by ring)
  · have hlamk : ¬ Antitone (fun i => lam i + k) :=
      fun hk => hlam ((antitone_add_const_iff lam k).mp hk)
    simp [laurentSchur, hlam, hlamk]

@[simp] theorem laurentSchur_weylAct (w : Equiv.Perm (Fin n)) (alpha : Fin n → Rˣ)
    (lam : Fin n → ℤ) : laurentSchur (weylAct w alpha) lam = laurentSchur alpha lam := by
  unfold laurentSchur
  split_ifs with hlam
  · have hprod : (∏ i : Fin n, weylAct w alpha i) = ∏ i : Fin n, alpha i :=
      Equiv.prod_comp w.symm alpha
    have hcoe : (fun i : Fin n => ((weylAct w alpha i : Rˣ) : R)) =
        weylAct w (fun i : Fin n => (alpha i : R)) := rfl
    rw [hprod, hcoe, normalizedTorusSchur_weylAct]
  · rfl

/-- The `δ_B^{1/2}`-coupled spherical Whittaker torus function `W_α(λ)`. -/
@[expose]
noncomputable def whittakerTorusProfile (q_half : Rˣ) (alpha : Fin n → Rˣ) (lam : Fin n → ℤ) : R :=
  if Antitone lam then
    (((q_half ^ (-weylTwoRhoExponent lam) : Rˣ) : R) * laurentSchur alpha lam)
  else 0

@[simp] theorem whittakerTorusProfile_zero (q_half : Rˣ) (alpha : Fin n → Rˣ) :
    whittakerTorusProfile q_half alpha 0 = 1 := by
  simp [whittakerTorusProfile, show Antitone (0 : Fin n → ℤ) from fun _ _ _ => le_rfl]

theorem whittakerTorusProfile_of_not_antitone (q_half : Rˣ) (alpha : Fin n → Rˣ) {lam : Fin n → ℤ}
    (h : ¬ Antitone lam) : whittakerTorusProfile q_half alpha lam = 0 := by
  simp [whittakerTorusProfile, h]

theorem whittakerTorusProfile_add_const (q_half : Rˣ) (alpha : Fin n → Rˣ) (lam : Fin n → ℤ)
    (k : ℤ) : whittakerTorusProfile q_half alpha (fun i => lam i + k) =
      (((∏ i : Fin n, alpha i) ^ k : Rˣ) : R) * whittakerTorusProfile q_half alpha lam := by
  by_cases hlam : Antitone lam
  · have hlamk : Antitone (fun i => lam i + k) := (antitone_add_const_iff lam k).mpr hlam
    simp only [whittakerTorusProfile, hlam, hlamk, ↓reduceIte]
    rw [weylTwoRhoExponent_add, weylTwoRhoExponent_const, add_zero, laurentSchur_add_const,
      mul_left_comm]
  · have hlamk : ¬ Antitone (fun i => lam i + k) :=
      fun hk => hlam ((antitone_add_const_iff lam k).mp hk)
    simp [whittakerTorusProfile, hlam, hlamk]

@[simp] theorem whittakerTorusProfile_weylAct (w : Equiv.Perm (Fin n)) (q_half : Rˣ)
    (alpha : Fin n → Rˣ) (lam : Fin n → ℤ) :
    whittakerTorusProfile q_half (weylAct w alpha) lam =
      whittakerTorusProfile q_half alpha lam := by
  unfold whittakerTorusProfile
  split_ifs
  · rw [laurentSchur_weylAct]
  · rfl

/-- Minuscule indicator coweight `1_I : Fin n → ℤ` associated to `I : Finset (Fin n)`. -/
@[expose] def indicatorCoweight (I : Finset (Fin n)) (i : Fin n) : ℤ := if i ∈ I then 1 else 0

@[simp] theorem indicatorCoweight_apply (I : Finset (Fin n)) (i : Fin n) :
    indicatorCoweight I i = if i ∈ I then 1 else 0 := rfl

private theorem coe_ite_mem_eq_indicator (I : Finset (Fin n)) (k : Fin n) :
    (((if k ∈ I then 1 else 0 : ℕ) : ℤ)) = indicatorCoweight I k := by
  by_cases hk : k ∈ I
  · simp [indicatorCoweight, hk]
  · simp [indicatorCoweight, hk]

/-- Normalized `r`-th spherical Hecke operator on torus functions `W : (Fin n → ℤ) → R`. -/
@[expose] noncomputable def torusHeckeOp (q_half : Rˣ) (r : ℕ) (W : (Fin n → ℤ) → R)
    (lam : Fin n → ℤ) : R :=
  ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
    (((q_half ^ weylTwoRhoExponent (indicatorCoweight I) : Rˣ) : R) *
      W (fun i => lam i + indicatorCoweight I i))

theorem torusHeckeOp_top (q_half : Rˣ) (W : (Fin n → ℤ) → R) (lam : Fin n → ℤ) :
    torusHeckeOp q_half n W lam = W (fun i => lam i + 1) := by
  unfold torusHeckeOp
  have hpow : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [hpow, Finset.sum_singleton, show indicatorCoweight (Finset.univ : Finset (Fin n)) =
    fun _ => 1 from funext fun _ => by simp [indicatorCoweight], weylTwoRhoExponent_const,
    zpow_zero, Units.val_one, one_mul]

private noncomputable def strippedYoungFn (q_half : Rˣ) (W : (Fin n → ℤ) → R) (m : ℤ)
    (τ : YoungDiagram) : R :=
  if τ.colLen 0 ≤ n then
    (((q_half ^ weylTwoRhoExponent (fun i : Fin n => m + (τ.rowLen i : ℤ)) : Rˣ) : R) *
      W (fun i : Fin n => m + (τ.rowLen i : ℤ)))
  else 0

private theorem torusHeckeOp_eq_pieriHeckeOp_stripped (q_half : Rˣ) (r : ℕ)
    {W : (Fin n → ℤ) → R} (hW_dom : ∀ μ', ¬ Antitone μ' → W μ' = 0) {lam : Fin n → ℤ}
    (hlam : Antitone lam) (m : ℤ) (hm : ∀ i : Fin n, m ≤ lam i) :
    (((q_half ^ weylTwoRhoExponent lam : Rˣ) : R) * torusHeckeOp q_half r W lam) =
      pieriHeckeOp r (strippedYoungFn q_half W m)
        (YoungDiagram.ofRowLensFin (fun i : Fin n => (lam i - m).natAbs)
          (antitone_natAbs_sub hlam m hm)) := by
  classical
  set ν := YoungDiagram.ofRowLensFin (fun i : Fin n => (lam i - m).natAbs)
    (antitone_natAbs_sub hlam m hm)
  have hνn : ν.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hν_row : ∀ i : Fin n, (ν.rowLen i : ℤ) = lam i - m := fun i => by
    dsimp only [ν]
    rw [YoungDiagram.rowLen_ofRowLensFin]
    exact Int.natAbs_of_nonneg (sub_nonneg.mpr (hm i))
  unfold torusHeckeOp pieriHeckeOp
  rw [Finset.mul_sum, filter_decPred_eq]
  set term : Finset (Fin n) → R := fun I => (((q_half ^ weylTwoRhoExponent lam : Rˣ) : R) *
    (((q_half ^ weylTwoRhoExponent (indicatorCoweight I) : Rˣ) : R) *
      W (fun i => lam i + indicatorCoweight I i)))
  have hanti_of_ne (I : Finset (Fin n)) (hne : term I ≠ 0) :
      Antitone (fun i : Fin n => ν.rowLen i + if i ∈ I then 1 else 0) := by
    have hdom_I : Antitone (fun i => lam i + indicatorCoweight I i) := by
      by_contra hnot
      dsimp only [term] at hne
      rw [hW_dom _ hnot, mul_zero, mul_zero] at hne
      exact hne rfl
    intro i j hij
    have h1 := hdom_I hij
    refine Int.ofNat_le.mp ?_
    rw [Nat.cast_add, Nat.cast_add, hν_row, hν_row, coe_ite_mem_eq_indicator,
      coe_ite_mem_eq_indicator]
    linarith
  have hval (I : Finset (Fin n))
      (hanti : Antitone (fun i : Fin n => ν.rowLen i + if i ∈ I then 1 else 0)) :
      term I = strippedYoungFn q_half W m (YoungDiagram.ofRowLensFin _ hanti) := by
    simp only [term, strippedYoungFn, YoungDiagram.colLen_zero_ofRowLensFin_le _ _, ↓reduceIte]
    have hfun : (fun i : Fin n => m + (((YoungDiagram.ofRowLensFin _ hanti).rowLen i : ℕ) : ℤ)) =
        fun i : Fin n => lam i + indicatorCoweight I i := funext fun i => by
      rw [YoungDiagram.rowLen_ofRowLensFin, Nat.cast_add, hν_row, coe_ite_mem_eq_indicator]
      ring
    rw [hfun, ← mul_assoc, ← Units.val_mul, ← zpow_add, ← weylTwoRhoExponent_add]
  refine Finset.sum_bij_ne_zero
    (fun I hI hne => (YoungDiagram.ofRowLensFin _ (hanti_of_ne I hne)).toPartition
      (by rw [YoungDiagram.card_ofRowLensFin_add_ite (hanti_of_ne I hne) hνn,
        Finset.mem_powersetCard_univ.mp hI]))
    (fun I _ hne => ?_) (fun I₁ _ hne₁ I₂ _ hne₂ heq => ?_) (fun p hp hp_ne => ?_)
    (fun I _ hne => ?_)
  · rw [Finset.mem_filter, YoungDiagram.ofPartition_toPartition]
    exact ⟨Finset.mem_univ _, YoungDiagram.isVerticalStrip_ofRowLensFin (hanti_of_ne I hne) hνn⟩
  · have hdiag : YoungDiagram.ofRowLensFin _ (hanti_of_ne I₁ hne₁) =
        YoungDiagram.ofRowLensFin _ (hanti_of_ne I₂ hne₂) := by
      simpa only [YoungDiagram.ofPartition_toPartition] using congrArg YoungDiagram.ofPartition heq
    ext j
    have hrw := congrArg (fun τ : YoungDiagram => τ.rowLen j) hdiag
    rw [YoungDiagram.rowLen_ofRowLensFin (fun i : Fin n => ν.rowLen i + if i ∈ I₁ then 1 else 0),
      YoungDiagram.rowLen_ofRowLensFin (fun i : Fin n => ν.rowLen i + if i ∈ I₂ then 1 else 0)]
      at hrw
    have hite := Nat.add_left_cancel hrw
    by_cases hj1 : j ∈ I₁
    · by_cases hj2 : j ∈ I₂
      · simp [hj1, hj2]
      · simp [hj1, hj2] at hite
    · by_cases hj2 : j ∈ I₂
      · simp [hj1, hj2] at hite
      · simp [hj1, hj2]
  · have hstrip := (Finset.mem_filter.mp hp).2
    have hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ n := by
      by_contra hgt
      simp only [strippedYoungFn, hgt, ↓reduceIte] at hp_ne
      exact hp_ne rfl
    set I := YoungDiagram.lengthenedRows n (YoungDiagram.ofPartition p) ν
    have hcardI : I.card = r := Nat.add_left_cancel
      ((YoungDiagram.card_ofPartition p).symm.trans
        (hstrip.card_eq_add_card_lengthenedRows (N := n) hcol)).symm
    have hneI : term I ≠ 0 := by
      rw [hval I (hstrip.antitone_rowLen_add_ite (N := n)), hstrip.ofRowLensFin_lengthenedRows hcol]
      exact hp_ne
    refine ⟨I, Finset.mem_powersetCard_univ.mpr hcardI, hneI, YoungDiagram.ofPartition_injective ?_⟩
    rw [YoungDiagram.ofPartition_toPartition]
    exact hstrip.ofRowLensFin_lengthenedRows hcol
  · rw [YoungDiagram.ofPartition_toPartition]
    exact hval I (hanti_of_ne I hne)

/-- **Torus Spherical Hecke Eigenfunction Theorem** on all dominant coweights. -/
theorem torusHeckeOp_whittakerTorusProfile (q_half : Rˣ) (alpha : Fin n → Rˣ) (r : ℕ)
    {lam : Fin n → ℤ} (hlam : Antitone lam) :
    torusHeckeOp q_half r (whittakerTorusProfile q_half alpha) lam =
      MvPolynomial.eval (fun i => (alpha i : R)) (MvPolynomial.esymm (Fin n) R r) *
        whittakerTorusProfile q_half alpha lam := by
  refine (q_half ^ weylTwoRhoExponent lam).isUnit.mul_left_cancel ?_
  set m := minCoweightEntry lam
  have hm := minCoweightEntry_le_of_antitone hlam
  rw [torusHeckeOp_eq_pieriHeckeOp_stripped q_half r
    (fun _ h => whittakerTorusProfile_of_not_antitone q_half alpha h) hlam m hm]
  set ν := YoungDiagram.ofRowLensFin (fun i : Fin n => (lam i - m).natAbs)
    (antitone_natAbs_sub hlam m hm)
  have hF_eq : strippedYoungFn q_half (whittakerTorusProfile q_half alpha) m =
      fun τ => (((∏ i : Fin n, alpha i) ^ m : Rˣ) : R) *
        normalizedTorusSchur (fun i => (alpha i : R)) τ := funext fun τ => by
    by_cases hτ : τ.colLen 0 ≤ n
    · simp only [strippedYoungFn, hτ, ↓reduceIte]
      have hshift : (fun i : Fin n => m + (τ.rowLen i : ℤ)) =
          fun i : Fin n => (τ.rowLen i : ℤ) + m := funext fun _ => by ring
      have hanti_τ : Antitone (fun i : Fin n => (τ.rowLen i : ℤ)) := fun i j hij =>
        Int.ofNat_le.mpr (τ.rowLen_anti i j hij)
      rw [hshift, whittakerTorusProfile_add_const, weylTwoRhoExponent_add, weylTwoRhoExponent_const,
        add_zero]
      simp only [whittakerTorusProfile, hanti_τ, ↓reduceIte]
      rw [laurentSchur_coe_rowLen alpha hτ]
      have hv := val_zpow_mul_neg q_half (weylTwoRhoExponent (fun i : Fin n => (τ.rowLen i : ℤ)))
      linear_combination (((∏ i : Fin n, alpha i) ^ m : Rˣ) : R) *
        normalizedTorusSchur (fun i => (alpha i : R)) τ * hv
    · simp only [strippedYoungFn, hτ, ↓reduceIte]
      rw [normalizedTorusSchur_of_lt_colLen _ (Nat.lt_of_not_le hτ), mul_zero]
  rw [hF_eq, pieriHeckeOp_smul, pieriHeckeOp_normalizedTorusSchur]
  simp only [whittakerTorusProfile, hlam, ↓reduceIte]
  rw [laurentSchur_eq_zpow_mul_of_le alpha hlam m hm]
  have hu := val_zpow_mul_neg q_half (weylTwoRhoExponent lam)
  linear_combination -MvPolynomial.eval (fun i => (alpha i : R)) (MvPolynomial.esymm (Fin n) R r) *
    (((∏ i : Fin n, alpha i) ^ m : Rˣ) : R) *
    normalizedTorusSchur (fun i => (alpha i : R)) ν * hu

private theorem eval_esymm_top (alpha : Fin n → R) :
    MvPolynomial.eval alpha (MvPolynomial.esymm (Fin n) R n) = ∏ i : Fin n, alpha i := by
  rw [MvPolynomial.esymm]
  have hpow : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [hpow, Finset.sum_singleton, map_prod]
  simp

private theorem shift_nat_of_torusHeckeOp_top (q_half : Rˣ) (alpha : Fin n → Rˣ)
    {W : (Fin n → ℤ) → R} (htop : ∀ lam : Fin n → ℤ, Antitone lam →
      torusHeckeOp q_half n W lam =
        MvPolynomial.eval (fun i => (alpha i : R)) (MvPolynomial.esymm (Fin n) R n) * W lam)
    (k : ℕ) {lam : Fin n → ℤ} (hlam : Antitone lam) :
    W (fun i => lam i + (k : ℤ)) = (((∏ i : Fin n, alpha i) ^ k : Rˣ) : R) * W lam := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := htop (fun i => lam i + (k : ℤ)) ((antitone_add_const_iff lam k).mpr hlam)
    rw [torusHeckeOp_top, eval_esymm_top] at hstep
    have hfun : (fun i : Fin n => lam i + ((k + 1 : ℕ) : ℤ)) =
        fun i : Fin n => (lam i + (k : ℤ)) + 1 := funext fun _ => by
      push_cast
      ring
    rw [hfun, hstep, ih, ← mul_assoc, pow_succ', Units.val_mul, val_prod_units]

/-- **Uniqueness of the `δ_B^{1/2}`-coupled Spherical Whittaker Torus Function on all Dominant
Coweights** given `W 0 = 1`, vanishing off `Antitone`, and `torusHeckeOp` for `1 ≤ r ≤ n`. -/
theorem eq_whittakerTorusProfile_of_torusHeckeOp (q_half : Rˣ) (alpha : Fin n → Rˣ)
    {W : (Fin n → ℤ) → R} (h0 : W 0 = 1) (hdom : ∀ lam : Fin n → ℤ, ¬ Antitone lam → W lam = 0)
    (heigen : ∀ r : ℕ, 1 ≤ r → r ≤ n → ∀ lam : Fin n → ℤ, Antitone lam →
      torusHeckeOp q_half r W lam =
        MvPolynomial.eval (fun i => (alpha i : R)) (MvPolynomial.esymm (Fin n) R r) * W lam) :
    W = whittakerTorusProfile q_half alpha := by
  funext lam
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim lam 0, h0, whittakerTorusProfile_zero]
  · by_cases hlam : Antitone lam
    · set F₀ := strippedYoungFn q_half W 0
      have hF₀_bot : F₀ (⊥ : YoungDiagram) = 1 := by
        have hle0 : (⊥ : YoungDiagram).colLen 0 ≤ n := by simp
        simp only [F₀, strippedYoungFn, hle0, ↓reduceIte, zero_add]
        have hzero : (fun i : Fin n => (((⊥ : YoungDiagram).rowLen i : ℕ) : ℤ)) = 0 :=
          funext fun _ => by simp
        rw [hzero, weylTwoRhoExponent_zero, zpow_zero, Units.val_one, one_mul, h0]
      have hF₀_supp : ∀ τ : YoungDiagram, n < τ.colLen 0 → F₀ τ = 0 := fun τ hτ => by
        simp [F₀, strippedYoungFn, Nat.not_le.mpr hτ]
      have hF₀_eigen : ∀ r : ℕ, 1 ≤ r → r ≤ n → ∀ ν : YoungDiagram,
          pieriHeckeOp r F₀ ν =
            MvPolynomial.eval (fun i => (alpha i : R)) (MvPolynomial.esymm (Fin n) R r) *
              F₀ ν := by
        intro r hr1 hrn ν
        by_cases hν : ν.colLen 0 ≤ n
        · set lam_ν : Fin n → ℤ := fun i => (ν.rowLen i : ℤ)
          have hanti_ν : Antitone lam_ν := fun i j hij => Int.ofNat_le.mpr (ν.rowLen_anti i j hij)
          have hbridge := torusHeckeOp_eq_pieriHeckeOp_stripped q_half r hdom hanti_ν 0
            (fun _ => Nat.cast_nonneg _)
          rw [ofRowLensFin_coe_rowLen hν hanti_ν] at hbridge
          change _ = pieriHeckeOp r F₀ ν at hbridge
          rw [← hbridge, heigen r hr1 hrn lam_ν hanti_ν]
          simp only [F₀, strippedYoungFn, hν, ↓reduceIte, zero_add]
          ring
        · have hgt := Nat.lt_of_not_le hν
          rw [hF₀_supp ν hgt, mul_zero]
          unfold pieriHeckeOp
          refine Finset.sum_eq_zero fun p hp => ?_
          classical
          rw [filter_decPred_eq, Finset.mem_filter] at hp
          exact hF₀_supp _ (lt_of_lt_of_le hgt (YoungDiagram.colLen_le_of_le hp.2.le 0))
      have hF₀_eq := eq_normalizedTorusSchur_of_pieriHeckeOp hF₀_bot hF₀_supp hF₀_eigen
      have hW_eff (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
          W (fun i : Fin n => (μ.rowLen i : ℤ)) =
            whittakerTorusProfile q_half alpha (fun i : Fin n => (μ.rowLen i : ℤ)) := by
        set u := q_half ^ weylTwoRhoExponent (fun i : Fin n => (μ.rowLen i : ℤ))
        refine u.isUnit.mul_left_cancel ?_
        have h1 : (u : R) * W (fun i : Fin n => (μ.rowLen i : ℤ)) = F₀ μ := by
          simp [F₀, strippedYoungFn, hμ, u]
        have hanti_μ : Antitone (fun i : Fin n => (μ.rowLen i : ℤ)) := fun i j hij =>
          Int.ofNat_le.mpr (μ.rowLen_anti i j hij)
        rw [h1, hF₀_eq]
        simp only [whittakerTorusProfile, hanti_μ, ↓reduceIte]
        rw [laurentSchur_coe_rowLen alpha hμ, ← mul_assoc,
          val_zpow_mul_neg q_half (weylTwoRhoExponent (fun i : Fin n => (μ.rowLen i : ℤ))), one_mul]
      set k : ℕ := (-minCoweightEntry lam).natAbs
      have hk_nonneg : ∀ i : Fin n, 0 ≤ lam i + (k : ℤ) := fun i => by
        have := minCoweightEntry_le_of_antitone hlam i
        rcases le_or_gt 0 (-minCoweightEntry lam) with hneg | _
        · have := Int.natAbs_of_nonneg hneg
          omega
        · have := Nat.cast_nonneg (α := ℤ) k
          omega
      have hlam_k_anti := (antitone_add_const_iff lam k).mpr hlam
      set μ_k := YoungDiagram.ofRowLensFin (fun i : Fin n => (lam i + (k : ℤ) - 0).natAbs)
        (antitone_natAbs_sub hlam_k_anti 0 (fun i => by simpa using hk_nonneg i))
      have hrow_μk : (fun i : Fin n => (μ_k.rowLen i : ℤ)) = fun i : Fin n => lam i + (k : ℤ) :=
        funext fun i => by
          dsimp only [μ_k]
          rw [YoungDiagram.rowLen_ofRowLensFin]
          simpa using Int.natAbs_of_nonneg (hk_nonneg i)
      have heq_shifted : W (fun i => lam i + (k : ℤ)) =
          whittakerTorusProfile q_half alpha (fun i => lam i + (k : ℤ)) := by
        rw [← hrow_μk]
        exact hW_eff μ_k (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
      rw [shift_nat_of_torusHeckeOp_top q_half alpha (heigen n hn le_rfl) k hlam,
        whittakerTorusProfile_add_const, zpow_natCast] at heq_shifted
      exact ((∏ i : Fin n, alpha i) ^ k).isUnit.mul_left_cancel heq_shifted
    · rw [hdom lam hlam, whittakerTorusProfile_of_not_antitone q_half alpha hlam]

/-! ### 5. Concrete Evaluations over `ℤ`, `ℚ`, `ℂ` and Sharpness Counterexamples -/

theorem antitone_fin2 {α : Type*} [Preorder α] {a b : α} (hab : b ≤ a) :
    Antitone (![a, b] : Fin 2 → α) := fun i j hij => by
  fin_cases i
  · fin_cases j
    · exact le_rfl
    · exact hab
  · fin_cases j
    · exact absurd hij (by simp)
    · exact le_rfl

/-- Single-row Young diagram `(a)` constructed via `YoungDiagram.ofRowLensFin`. -/
@[expose] def singleRowDiagram (a : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (![a] : Fin 1 → ℕ)
    (show Antitone (![a] : Fin 1 → ℕ) from fun i j _ => by rw [Subsingleton.elim i j])

/-- Two-row Young diagram `(a, b)` (`b ≤ a`) constructed via `YoungDiagram.ofRowLensFin`. -/
@[expose] def twoRowDiagram (a b : ℕ) (hab : b ≤ a) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (![a, b] : Fin 2 → ℕ) (antitone_fin2 hab)

private theorem rowLen_singleRow_zero (a : ℕ) : (singleRowDiagram a).rowLen 0 = a :=
  YoungDiagram.rowLen_ofRowLensFin (![a] : Fin 1 → ℕ) _ (0 : Fin 1)

private theorem singleRowDiagram_props (a : ℕ) :
    (singleRowDiagram a).colLen 0 ≤ 1 ∧ (singleRowDiagram a).card = a := by
  refine ⟨YoungDiagram.colLen_zero_ofRowLensFin_le _ _, ?_⟩
  rw [singleRowDiagram, YoungDiagram.card_ofRowLensFin]
  simp

private theorem rowLen_twoRow_zero (a b : ℕ) (hab : b ≤ a) :
    (twoRowDiagram a b hab).rowLen 0 = a :=
  YoungDiagram.rowLen_ofRowLensFin (![a, b] : Fin 2 → ℕ) _ (0 : Fin 2)

private theorem rowLen_twoRow_one (a b : ℕ) (hab : b ≤ a) :
    (twoRowDiagram a b hab).rowLen 1 = b :=
  YoungDiagram.rowLen_ofRowLensFin (![a, b] : Fin 2 → ℕ) _ (1 : Fin 2)

private theorem colTwoDiagram_props :
    (twoRowDiagram 1 1 le_rfl).rowLen 0 ≤ 1 ∧ (twoRowDiagram 1 1 le_rfl).card = 2 := by
  refine ⟨le_of_eq (rowLen_twoRow_zero 1 1 le_rfl), ?_⟩
  rw [twoRowDiagram, YoungDiagram.card_ofRowLensFin]
  simp

private theorem det_esymmInt_two_cols {N : ℕ} {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 2)
    (hc1 : μ.colLen 1 = 1) : TauCeti.diagramSchurPoly N R μ =
      MvPolynomial.esymm (Fin N) R (μ.colLen 0) * MvPolynomial.esymm (Fin N) R 1 -
        MvPolynomial.esymm (Fin N) R (μ.colLen 0 + 1) := by
  rw [TauCeti.diagramSchurPoly_eq_det_esymmInt N μ hr, Matrix.det_fin_two]
  dsimp only [Matrix.of_apply, Fin.val_zero, Fin.val_one]
  rw [show ((μ.colLen 0 : ℤ) - (0 : ℕ) + (0 : ℕ)) = ((μ.colLen 0 : ℕ) : ℤ) by omega,
    show ((μ.colLen 0 : ℤ) - (0 : ℕ) + (1 : ℕ)) = ((μ.colLen 0 + 1 : ℕ) : ℤ) by omega,
    show ((μ.colLen 1 : ℤ) - (1 : ℕ) + (0 : ℕ)) = 0 by omega,
    show ((μ.colLen 1 : ℤ) - (1 : ℕ) + (1 : ℕ)) = ((1 : ℕ) : ℤ) by omega,
    TauCeti.esymmInt_natCast, TauCeti.esymmInt_natCast, TauCeti.esymmInt_zero,
    TauCeti.esymmInt_natCast, mul_one]

private theorem eval_symm_fin2 (x y : R) :
    MvPolynomial.eval ![x, y] (MvPolynomial.esymm (Fin 2) R 1) = x + y ∧
      MvPolynomial.eval ![x, y] (MvPolynomial.esymm (Fin 2) R 2) = x * y ∧
      MvPolynomial.eval ![x, y] (MvPolynomial.hsymm (Fin 2) R 2) = x ^ 2 + x * y + y ^ 2 := by
  have he1 : MvPolynomial.eval ![x, y] (MvPolynomial.esymm (Fin 2) R 1) = x + y := by
    rw [MvPolynomial.esymm_one, map_sum, Fin.sum_univ_two]
    simp
  have he2 : MvPolynomial.eval ![x, y] (MvPolynomial.esymm (Fin 2) R 2) = x * y := by
    rw [eval_esymm_top, Fin.prod_univ_two]
    rfl
  refine ⟨he1, he2, ?_⟩
  set μ := singleRowDiagram 2
  have hc0 : μ.colLen 0 = 1 := le_antisymm (singleRowDiagram_props 2).1 (Nat.succ_le_iff.mpr <| by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_singleRow_zero]
    omega)
  have hc1 : μ.colLen 1 = 1 :=
    le_antisymm ((μ.colLen_anti 0 1 (by omega)).trans (singleRowDiagram_props 2).1)
      (Nat.succ_le_iff.mpr <| by
        rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_singleRow_zero]
        omega)
  have hjt := congrArg (MvPolynomial.eval ![x, y])
    (det_esymmInt_two_cols (N := 2) (R := R) (le_of_eq (rowLen_singleRow_zero 2)) hc1)
  rw [TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one (singleRowDiagram_props 2).1,
    (singleRowDiagram_props 2).2, hc0, map_sub, map_mul, he1, he2] at hjt
  rw [hjt]
  ring

private theorem coe_units_fin2 (x y : Rˣ) :
    (fun i : Fin 2 => ((![x, y] i : Rˣ) : R)) = ![(x : R), (y : R)] := by
  funext i
  fin_cases i
  · rfl
  · rfl

private theorem whittakerTorusProfile_fin2_apply (q_half x y : Rˣ) {a b : ℤ} (hab : b ≤ a) :
    whittakerTorusProfile q_half ![x, y] ![a, b] =
      ((q_half ^ (-(a - b)) : Rˣ) : R) * (((x * y) ^ b : Rˣ) : R) *
        MvPolynomial.eval ![(x : R), (y : R)] (MvPolynomial.hsymm (Fin 2) R (a - b).natAbs) := by
  have hanti := antitone_fin2 hab
  simp only [whittakerTorusProfile, laurentSchur, hanti, ↓reduceIte, ↓reduceDIte]
  have hrho : weylTwoRhoExponent (![a, b] : Fin 2 → ℤ) = a - b := by
    rw [weylTwoRhoExponent, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hdiag : coweightDiagram (![a, b] : Fin 2 → ℤ) hanti = singleRowDiagram (a - b).natAbs := by
    refine YoungDiagram.rowLen_injective (funext fun j => ?_)
    rcases j with _ | _ | j
    · exact (YoungDiagram.rowLen_ofRowLensFin _ _ (0 : Fin 2)).trans (rowLen_singleRow_zero _).symm
    · rw [singleRowDiagram, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl]
      simpa [coweightDiagram, minCoweightEntry] using
        YoungDiagram.rowLen_ofRowLensFin
          (fun i : Fin 2 => ((![a, b] : Fin 2 → ℤ) i - minCoweightEntry ![a, b]).natAbs)
          (antitone_natAbs_sub hanti _ (minCoweightEntry_le_of_antitone hanti)) (1 : Fin 2)
    · unfold coweightDiagram singleRowDiagram
      rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
        YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]
  rw [hrho, hdiag, show minCoweightEntry (![a, b] : Fin 2 → ℤ) = b from rfl, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, coe_units_fin2,
    normalizedTorusSchur_eq_eval,
    TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one (singleRowDiagram_props _).1,
    (singleRowDiagram_props _).2, mul_assoc]

theorem normalizedTorusSchur_gl2_int_values :
    normalizedTorusSchur (![2, 3] : Fin 2 → ℤ) (⊥ : YoungDiagram) = 1 ∧
      normalizedTorusSchur (![2, 3] : Fin 2 → ℤ) (singleRowDiagram 1) = 5 ∧
      normalizedTorusSchur (![2, 3] : Fin 2 → ℤ) (twoRowDiagram 1 1 le_rfl) = 6 ∧
      normalizedTorusSchur (![2, 3] : Fin 2 → ℤ) (singleRowDiagram 2) = 19 := by
  obtain ⟨_, he2, hh2⟩ := eval_symm_fin2 (2 : ℤ) 3
  refine ⟨normalizedTorusSchur_bot _, ?_, ?_, ?_⟩
  · rw [normalizedTorusSchur_eq_eval,
      TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one (singleRowDiagram_props 1).1,
      (singleRowDiagram_props 1).2, MvPolynomial.hsymm_one, map_sum, Fin.sum_univ_two]
    norm_num
  · rw [normalizedTorusSchur_eq_eval,
      TauCeti.diagramSchurPoly_eq_esymm_of_rowLen_le_one colTwoDiagram_props.1,
      colTwoDiagram_props.2, he2]
    norm_num
  · rw [normalizedTorusSchur_eq_eval,
      TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one (singleRowDiagram_props 2).1,
      (singleRowDiagram_props 2).2, hh2]
    norm_num

theorem whittakerTorusProfile_gl2_rat_values :
    let q_half : ℚˣ := Units.mk0 2 (by norm_num)
    let alpha : Fin 2 → ℚˣ := ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
    whittakerTorusProfile q_half alpha ![0, 0] = 1 ∧
      whittakerTorusProfile q_half alpha ![1, -1] = 19 / 24 := by
  dsimp only
  obtain ⟨-, -, hh2⟩ := eval_symm_fin2 (2 : ℚ) 3
  refine ⟨by
    rw [whittakerTorusProfile_fin2_apply _ _ _ le_rfl]
    simp, ?_⟩
  rw [whittakerTorusProfile_fin2_apply _ _ _ (by omega)]
  change ((Units.mk0 (2 : ℚ) (by norm_num) ^ (-2 : ℤ) : ℚˣ) : ℚ) *
    (((Units.mk0 2 (by norm_num) * Units.mk0 3 (by norm_num)) ^ (-1 : ℤ) : ℚˣ) : ℚ) *
    MvPolynomial.eval ![2, 3] (MvPolynomial.hsymm (Fin 2) ℚ 2) = 19 / 24
  rw [hh2]
  norm_num

theorem whittakerTorusProfile_gl2_complex_values :
    let q_half : ℂˣ := Units.mk0 3 (by norm_num)
    let alpha : Fin 2 → ℂˣ := ![Units.mk0 Complex.I Complex.I_ne_zero,
      Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)]
    whittakerTorusProfile q_half alpha ![1, 0] = 0 ∧
      whittakerTorusProfile q_half alpha ![2, 0] = -1 / 9 := by
  dsimp only
  obtain ⟨-, -, hh2⟩ := eval_symm_fin2 Complex.I (-Complex.I)
  refine ⟨?_, ?_⟩
  · rw [whittakerTorusProfile_fin2_apply _ _ _ (by omega)]
    change _ * _ * MvPolynomial.eval ![Complex.I, -Complex.I] (MvPolynomial.hsymm (Fin 2) ℂ 1) = 0
    rw [MvPolynomial.hsymm_one, map_sum, Fin.sum_univ_two]
    simp
  · rw [whittakerTorusProfile_fin2_apply _ _ _ (by omega)]
    change ((Units.mk0 (3 : ℂ) (by norm_num) ^ (-2 : ℤ) : ℂˣ) : ℂ) * 1 *
      MvPolynomial.eval ![Complex.I, -Complex.I] (MvPolynomial.hsymm (Fin 2) ℂ 2) = -1 / 9
    rw [hh2, show ((Units.mk0 (3 : ℂ) (by norm_num) ^ (-2 : ℤ) : ℂˣ) : ℂ) = 1 / 9 by norm_num,
      show Complex.I ^ 2 + Complex.I * -Complex.I + (-Complex.I) ^ 2 = (-1 : ℂ) by
        linear_combination Complex.I_sq]
    norm_num

theorem sharpness_drop_top_esymm_gl2 :
    let F₁ := normalizedTorusSchur (![2, 2] : Fin 2 → ℤ)
    let F₂ := normalizedTorusSchur (![1, 3] : Fin 2 → ℤ)
    F₁ ⊥ = 1 ∧ F₂ ⊥ = 1 ∧ (∀ μ : YoungDiagram, 2 < μ.colLen 0 → F₁ μ = 0 ∧ F₂ μ = 0) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ 1 → ∀ ν : YoungDiagram,
        pieriHeckeOp r F₁ ν = 4 * F₁ ν ∧ pieriHeckeOp r F₂ ν = 4 * F₂ ν) ∧
      F₁ (twoRowDiagram 1 1 le_rfl) ≠ F₂ (twoRowDiagram 1 1 le_rfl) := by
  dsimp only
  obtain ⟨he1_1, he2_1, -⟩ := eval_symm_fin2 (2 : ℤ) 2
  obtain ⟨he1_2, he2_2, -⟩ := eval_symm_fin2 (1 : ℤ) 3
  refine ⟨normalizedTorusSchur_bot _, normalizedTorusSchur_bot _,
    fun _ hμ => ⟨normalizedTorusSchur_of_lt_colLen _ hμ, normalizedTorusSchur_of_lt_colLen _ hμ⟩,
    ?_, ?_⟩
  · intro r hr1 hrle ν
    obtain rfl : r = 1 := by omega
    rw [pieriHeckeOp_normalizedTorusSchur, pieriHeckeOp_normalizedTorusSchur, he1_1, he1_2]
    norm_num
  · rw [normalizedTorusSchur_eq_eval, normalizedTorusSchur_eq_eval,
      TauCeti.diagramSchurPoly_eq_esymm_of_rowLen_le_one colTwoDiagram_props.1,
      colTwoDiagram_props.2, he2_1, he2_2]
    norm_num

theorem sharpness_drop_top_torusHeckeOp_gl2 :
    let q_half : ℚˣ := Units.mk0 2 (by norm_num)
    let W₁ := whittakerTorusProfile q_half ![Units.mk0 2 (by norm_num), Units.mk0 2 (by norm_num)]
    let W₂ := whittakerTorusProfile q_half ![Units.mk0 1 (by norm_num), Units.mk0 3 (by norm_num)]
    W₁ 0 = 1 ∧ W₂ 0 = 1 ∧ (∀ r : ℕ, 1 ≤ r → r ≤ 1 → ∀ lam : Fin 2 → ℤ, Antitone lam →
        torusHeckeOp q_half r W₁ lam = 4 * W₁ lam ∧ torusHeckeOp q_half r W₂ lam = 4 * W₂ lam) ∧
      W₁ ![1, 1] ≠ W₂ ![1, 1] := by
  dsimp only
  obtain ⟨he1_1, -, -⟩ := eval_symm_fin2 (2 : ℚ) 2
  obtain ⟨he1_2, -, -⟩ := eval_symm_fin2 (1 : ℚ) 3
  refine ⟨whittakerTorusProfile_zero _ _, whittakerTorusProfile_zero _ _, ?_, ?_⟩
  · intro r hr1 hrle lam hlam
    obtain rfl : r = 1 := by omega
    rw [torusHeckeOp_whittakerTorusProfile _ _ 1 hlam,
      torusHeckeOp_whittakerTorusProfile _ _ 1 hlam, coe_units_fin2, coe_units_fin2]
    dsimp only [Units.val_mk0]
    rw [he1_1, he1_2]
    norm_num
  · rw [whittakerTorusProfile_fin2_apply _ _ _ le_rfl,
      whittakerTorusProfile_fin2_apply _ _ _ le_rfl]
    simp only [sub_self, neg_zero, zpow_zero, Units.val_one, one_mul, Int.natAbs_zero,
      MvPolynomial.hsymm_zero, map_one, mul_one]
    norm_num

theorem sharpness_drop_colLen_support_gl2 :
    let F := normalizedTorusSchur (![3, 8] : Fin 2 → ℤ)
    let G := normalizedTorusSchur (![6, 6, -1] : Fin 3 → ℤ)
    let hook := twoRowDiagram 2 1 (by omega)
    G ⊥ = 1 ∧ hook.colLen 0 ≤ 2 ∧ (∀ r : ℕ, 1 ≤ r → r ≤ 2 → ∀ ν : YoungDiagram,
        pieriHeckeOp r G ν = MvPolynomial.eval (![3, 8] : Fin 2 → ℤ) (esymm (Fin 2) ℤ r) * G ν) ∧
      G hook ≠ F hook := by
  dsimp only
  obtain ⟨he1_a, he2_a, -⟩ := eval_symm_fin2 (3 : ℤ) 8
  have he1_b : eval (![6, 6, -1] : Fin 3 → ℤ) (esymm (Fin 3) ℤ 1) = 11 := by
    rw [MvPolynomial.esymm_one, map_sum, Fin.sum_univ_three]
    norm_num
  have he2_b : eval (![6, 6, -1] : Fin 3 → ℤ) (esymm (Fin 3) ℤ 2) = 24 := by
    have hpc : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) =
        {{0, 1}, {0, 2}, {1, 2}} := by
      ext s
      constructor
      · intro hs
        rw [Finset.mem_powersetCard] at hs
        have hc : sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hs.2]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
        have hs' : s = ({a} : Finset (Fin 3))ᶜ := by rw [← ha, compl_compl]
        rw [hs']
        simp only [Finset.mem_insert, Finset.mem_singleton]
        fin_cases a
        · right; right; ext x; fin_cases x <;> simp
        · right; left; ext x; fin_cases x <;> simp
        · left; ext x; fin_cases x <;> simp
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl) <;>
          simp [Finset.mem_powersetCard]
    have hne1 : ({0, 1} : Finset (Fin 3)) ∉ ({{0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := Finset.ext_iff.mp h 1; simp at this
      · have := Finset.ext_iff.mp h 0; simp at this
    have hne2 : ({0, 2} : Finset (Fin 3)) ∉ ({{1, 2}} : Finset (Finset (Fin 3))) := by
      simp only [Finset.mem_singleton]
      intro h
      have := Finset.ext_iff.mp h 0; simp at this
    rw [MvPolynomial.esymm, map_sum, hpc]
    simp only [map_prod, MvPolynomial.eval_X]
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
      Finset.prod_pair (by simp), Finset.prod_pair (by simp), Finset.prod_pair (by simp)]
    norm_num
  have he3_b : eval (![6, 6, -1] : Fin 3 → ℤ) (esymm (Fin 3) ℤ 3) = -36 := by
    rw [eval_esymm_top, Fin.prod_univ_three]
    norm_num
  have he3_a : eval (![3, 8] : Fin 2 → ℤ) (esymm (Fin 2) ℤ 3) = 0 := by
    rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp),
      Finset.sum_empty, map_zero]
  set hook := twoRowDiagram 2 1 (by omega)
  have hhook_col0_le : hook.colLen 0 ≤ 2 := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  refine ⟨normalizedTorusSchur_bot _, hhook_col0_le, ?_, ?_⟩
  · intro r hr1 hr2 ν
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
    · rw [pieriHeckeOp_normalizedTorusSchur, he1_b, he1_a]
      norm_num
    · rw [pieriHeckeOp_normalizedTorusSchur, he2_b, he2_a]
      norm_num
  · have hc0 : hook.colLen 0 = 2 := le_antisymm hhook_col0_le (Nat.succ_le_iff.mpr <| by
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_twoRow_one]
      omega)
    have hc1 : hook.colLen 1 = 1 := le_antisymm
      (by
        by_contra hgt
        have hr1 := YoungDiagram.mem_iff_lt_rowLen.mp
          (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hgt))
        rw [rowLen_twoRow_one] at hr1
        omega)
      (Nat.succ_le_iff.mpr <| by
        rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_twoRow_zero]
        omega)
    have hrow0 : hook.rowLen 0 ≤ 2 := le_of_eq (rowLen_twoRow_zero 2 1 (by omega))
    have hF_jt := congrArg (eval (![3, 8] : Fin 2 → ℤ))
      (det_esymmInt_two_cols (N := 2) (R := ℤ) hrow0 hc1)
    have hG_jt := congrArg (eval (![6, 6, -1] : Fin 3 → ℤ))
      (det_esymmInt_two_cols (N := 3) (R := ℤ) hrow0 hc1)
    rw [hc0, map_sub, map_mul, he2_a, he1_a, he3_a] at hF_jt
    rw [hc0, map_sub, map_mul, he2_b, he1_b, he3_b] at hG_jt
    rw [normalizedTorusSchur_eq_eval, normalizedTorusSchur_eq_eval, hG_jt, hF_jt]
    norm_num
end TorusWhittaker
end PaperLib.Automorphic.IwahoriWhittakerRecurrence
