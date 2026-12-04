module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.TriangleGroup.Signatures

import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.Pow

/-!
# Crystallographic Wallpaper Isomorphisms for Euclidean Triangle Groups

Planar integer-lattice rotations `R_3, R_4, R_6` on `ℤ × ℤ`, orientation-preserving wallpaper
semidirect products `p3`, `p4`, and `p6`, and explicit group isomorphisms `Δ(3, 3, 3) ≃* W_3`,
`Δ(2, 4, 4) ≃* W_4`, `Δ(2, 3, 6) ≃* W_6`, and `equivWallpaperOfEuclidean` for every Euclidean
signature `IsEuclideanSignature a b c`.

## Main declarations

* `TauCeti.TriangleGroup.liftZModAddAut`, `TauCeti.TriangleGroup.liftZModAddAut_apply`: lifting an
  additive automorphism `R : AddAut A` with `d • R = 0` to a `Multiplicative (ZMod d)` action on
  `Multiplicative A`.
* `TauCeti.TriangleGroup.latticeRot3`, `TauCeti.TriangleGroup.latticeRot4`,
  `TauCeti.TriangleGroup.latticeRot6`: planar integer-lattice rotation automorphisms on `ℤ × ℤ`
  of orders `3`, `4`, and `6`.
* `TauCeti.TriangleGroup.wallpaperAct3`, `TauCeti.TriangleGroup.wallpaperAct4`,
  `TauCeti.TriangleGroup.wallpaperAct6`, `TauCeti.TriangleGroup.WallpaperGroup3`,
  `TauCeti.TriangleGroup.WallpaperGroup4`, `TauCeti.TriangleGroup.WallpaperGroup6`: multiplicative
  rotation actions on `Multiplicative (ℤ × ℤ)` and orientation-preserving wallpaper groups `p3`,
  `p4`, and `p6`.
* `TauCeti.TriangleGroup.equivWallpaper3`, `TauCeti.TriangleGroup.equivWallpaper4`,
  `TauCeti.TriangleGroup.equivWallpaper6`, `TauCeti.TriangleGroup.latticeRotOfSignature`,
  `TauCeti.TriangleGroup.wallpaperActOfEuclidean`,
  `TauCeti.TriangleGroup.equivWallpaperOfEuclidean`: explicit semidirect product isomorphisms for
  `Δ(3, 3, 3)`, `Δ(2, 4, 4)`, `Δ(2, 3, 6)`, and any Euclidean signature `IsEuclideanSignature`.
-/

public section

namespace TauCeti.TriangleGroup

open Multiplicative

/-! ### Planar Lattice Rotations and Wallpaper Semidirect Products -/

/-- Multiplicative action `Multiplicative (ZMod d) →* MulAut (Multiplicative A)` induced by an
additive automorphism `R : AddAut A` satisfying `d • R = 0`. -/
def liftZModAddAut {A : Type*} [AddGroup A] (d : ℕ) (R : AddAut A)
    (hd : d • R = 0) : Multiplicative (ZMod d) →* MulAut (Multiplicative A) :=
  (MulAutMultiplicative A).symm.toMonoidHom.comp
    (AddMonoidHom.toMultiplicative
      (ZMod.lift d ⟨zmultiplesHom (AddAut A) R, (natCast_zsmul R d).trans hd⟩))

/-- Evaluation of `liftZModAddAut d R hd k` on `ofAdd a` via `((toAdd k).val • R) a`. -/
@[simp, grind =]
theorem liftZModAddAut_apply {A : Type*} [AddGroup A] (d : ℕ) [NeZero d] (R : AddAut A)
    (hd : d • R = 0) (k : Multiplicative (ZMod d)) (a : A) :
    liftZModAddAut d R hd k (ofAdd a) = ofAdd (((toAdd k).val • R) a) := by
  let φ := ZMod.lift d ⟨zmultiplesHom (AddAut A) R, (natCast_zsmul R d).trans hd⟩
  have hk : toAdd k = (((toAdd k).val : ℤ) : ZMod d) := by simp
  have hφ : φ (toAdd k) = (toAdd k).val • R :=
    (congrArg φ hk).trans ((ZMod.lift_coe d _ _).trans (natCast_zsmul R (toAdd k).val))
  exact congrArg (fun f : AddAut A ↦ ofAdd (f a)) hφ

/-- Three-fold planar lattice rotation automorphism `R_3(u, v) = (-v, u - v)` on `ℤ × ℤ`. -/
def latticeRot3 : AddAut (ℤ × ℤ) where
  toFun p := (-p.2, p.1 - p.2)
  invFun p := (p.2 - p.1, -p.1)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv p := by ext <;> dsimp <;> omega
  map_add' p q := by ext <;> dsimp <;> omega

/-- Defining formula for the underlying function of `latticeRot3`. -/
theorem latticeRot3_def :
    (latticeRot3 : ℤ × ℤ → ℤ × ℤ) = fun p ↦ (-p.2, p.1 - p.2) := (rfl)

/-- Evaluation of the three-fold lattice rotation `latticeRot3` on `p : ℤ × ℤ`. -/
@[simp, grind =]
theorem latticeRot3_apply (p : ℤ × ℤ) : latticeRot3 p = (-p.2, p.1 - p.2) := (rfl)

/-- Evaluation of the inverse `latticeRot3.symm` on `p : ℤ × ℤ`. -/
@[simp, grind =]
theorem latticeRot3_symm_apply (p : ℤ × ℤ) : latticeRot3.symm p = (p.2 - p.1, -p.1) := (rfl)

/-- The three-fold lattice rotation `latticeRot3` has additive order dividing `3` in
`AddAut (ℤ × ℤ)`. -/
@[simp, grind =]
theorem latticeRot3_nsmul_three : (3 : ℕ) • latticeRot3 = 0 := by
  ext ⟨u, v⟩ <;> simp [succ_nsmul, AddAut.add_apply]; omega

/-- The three-fold lattice rotation `latticeRot3` has cube `1` in
`Multiplicative (AddAut (ℤ × ℤ))`. -/
@[simp, grind =]
theorem latticeRot3_pow_three : (ofAdd latticeRot3) ^ 3 = 1 := by
  rw [← ofAdd_nsmul, latticeRot3_nsmul_three, ofAdd_zero]

/-- Four-fold planar lattice rotation automorphism `R_4(u, v) = (-v, u)` on `ℤ × ℤ`. -/
def latticeRot4 : AddAut (ℤ × ℤ) where
  toFun p := (-p.2, p.1)
  invFun p := (p.2, -p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> dsimp; omega

/-- Defining formula for the underlying function of `latticeRot4`. -/
theorem latticeRot4_def :
    (latticeRot4 : ℤ × ℤ → ℤ × ℤ) = fun p ↦ (-p.2, p.1) := (rfl)

/-- Evaluation of the four-fold lattice rotation `latticeRot4` on `p : ℤ × ℤ`. -/
@[simp, grind =]
theorem latticeRot4_apply (p : ℤ × ℤ) : latticeRot4 p = (-p.2, p.1) := (rfl)

/-- Evaluation of the inverse `latticeRot4.symm` on `p : ℤ × ℤ`. -/
@[simp, grind =]
theorem latticeRot4_symm_apply (p : ℤ × ℤ) : latticeRot4.symm p = (p.2, -p.1) := (rfl)

/-- The four-fold lattice rotation `latticeRot4` has additive order dividing `4` in
`AddAut (ℤ × ℤ)`. -/
@[simp, grind =]
theorem latticeRot4_nsmul_four : (4 : ℕ) • latticeRot4 = 0 := by
  ext ⟨u, v⟩ <;> simp [succ_nsmul, AddAut.add_apply]

/-- The four-fold lattice rotation `latticeRot4` has fourth power `1` in
`Multiplicative (AddAut (ℤ × ℤ))`. -/
@[simp, grind =]
theorem latticeRot4_pow_four : (ofAdd latticeRot4) ^ 4 = 1 := by
  rw [← ofAdd_nsmul, latticeRot4_nsmul_four, ofAdd_zero]

/-- Six-fold planar lattice rotation automorphism `R_6(u, v) = (-v, u + v)` on `ℤ × ℤ`. -/
def latticeRot6 : AddAut (ℤ × ℤ) where
  toFun p := (-p.2, p.1 + p.2)
  invFun p := (p.1 + p.2, -p.1)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv p := by ext <;> dsimp <;> omega
  map_add' p q := by ext <;> dsimp <;> omega

/-- Defining formula for the underlying function of `latticeRot6`. -/
theorem latticeRot6_def :
    (latticeRot6 : ℤ × ℤ → ℤ × ℤ) = fun p ↦ (-p.2, p.1 + p.2) := (rfl)

/-- Evaluation of the six-fold lattice rotation `latticeRot6` on `p : ℤ × ℤ`. -/
@[simp, grind =]
theorem latticeRot6_apply (p : ℤ × ℤ) : latticeRot6 p = (-p.2, p.1 + p.2) := (rfl)

/-- Evaluation of the inverse `latticeRot6.symm` on `p : ℤ × ℤ`. -/
@[simp, grind =]
theorem latticeRot6_symm_apply (p : ℤ × ℤ) : latticeRot6.symm p = (p.1 + p.2, -p.1) := (rfl)

/-- The six-fold lattice rotation `latticeRot6` has additive order dividing `6` in
`AddAut (ℤ × ℤ)`. -/
@[simp, grind =]
theorem latticeRot6_nsmul_six : (6 : ℕ) • latticeRot6 = 0 := by
  ext ⟨u, v⟩ <;> simp [succ_nsmul, AddAut.add_apply]

/-- The six-fold lattice rotation `latticeRot6` has sixth power `1` in
`Multiplicative (AddAut (ℤ × ℤ))`. -/
@[simp, grind =]
theorem latticeRot6_pow_six : (ofAdd latticeRot6) ^ 6 = 1 := by
  rw [← ofAdd_nsmul, latticeRot6_nsmul_six, ofAdd_zero]

/-- Three-fold wallpaper rotation action
`Multiplicative (ZMod 3) →* MulAut (Multiplicative (ℤ × ℤ))` generated by `latticeRot3`. -/
def wallpaperAct3 : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ℤ × ℤ)) :=
  liftZModAddAut 3 latticeRot3 latticeRot3_nsmul_three

/-- Evaluation of the three-fold wallpaper action `wallpaperAct3 k` on `ofAdd p`. -/
@[simp, grind =]
theorem wallpaperAct3_apply (k : Multiplicative (ZMod 3)) (p : ℤ × ℤ) :
    wallpaperAct3 k (ofAdd p) = ofAdd (((toAdd k).val • latticeRot3) p) :=
  liftZModAddAut_apply 3 latticeRot3 latticeRot3_nsmul_three k p

/-- Four-fold wallpaper rotation action
`Multiplicative (ZMod 4) →* MulAut (Multiplicative (ℤ × ℤ))` generated by `latticeRot4`. -/
def wallpaperAct4 : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ℤ × ℤ)) :=
  liftZModAddAut 4 latticeRot4 latticeRot4_nsmul_four

/-- Evaluation of the four-fold wallpaper action `wallpaperAct4 k` on `ofAdd p`. -/
@[simp, grind =]
theorem wallpaperAct4_apply (k : Multiplicative (ZMod 4)) (p : ℤ × ℤ) :
    wallpaperAct4 k (ofAdd p) = ofAdd (((toAdd k).val • latticeRot4) p) :=
  liftZModAddAut_apply 4 latticeRot4 latticeRot4_nsmul_four k p

/-- Six-fold wallpaper rotation action
`Multiplicative (ZMod 6) →* MulAut (Multiplicative (ℤ × ℤ))` generated by `latticeRot6`. -/
def wallpaperAct6 : Multiplicative (ZMod 6) →* MulAut (Multiplicative (ℤ × ℤ)) :=
  liftZModAddAut 6 latticeRot6 latticeRot6_nsmul_six

/-- Evaluation of the six-fold wallpaper action `wallpaperAct6 k` on `ofAdd p`. -/
@[simp, grind =]
theorem wallpaperAct6_apply (k : Multiplicative (ZMod 6)) (p : ℤ × ℤ) :
    wallpaperAct6 k (ofAdd p) = ofAdd (((toAdd k).val • latticeRot6) p) :=
  liftZModAddAut_apply 6 latticeRot6 latticeRot6_nsmul_six k p

/-- Orientation-preserving crystallographic wallpaper group `p3` (`(ℤ × ℤ) ⋊ (ℤ/3ℤ)`). -/
abbrev WallpaperGroup3 : Type :=
  Multiplicative (ℤ × ℤ) ⋊[wallpaperAct3] Multiplicative (ZMod 3)

/-- Orientation-preserving crystallographic wallpaper group `p4` (`(ℤ × ℤ) ⋊ (ℤ/4ℤ)`). -/
abbrev WallpaperGroup4 : Type :=
  Multiplicative (ℤ × ℤ) ⋊[wallpaperAct4] Multiplicative (ZMod 4)

/-- Orientation-preserving crystallographic wallpaper group `p6` (`(ℤ × ℤ) ⋊ (ℤ/6ℤ)`). -/
abbrev WallpaperGroup6 : Type :=
  Multiplicative (ℤ × ℤ) ⋊[wallpaperAct6] Multiplicative (ZMod 6)

/-! ### Private Semidirect Lifting Helpers -/

private def latticeLift {G : Type*} [Group G] (t₁ t₂ : G) (hcomm : Commute t₁ t₂) :
    Multiplicative (ℤ × ℤ) →* G where
  toFun m := t₁ ^ (toAdd m).1 * t₂ ^ (toAdd m).2
  map_one' := by simp
  map_mul' m₁ m₂ := by
    change t₁ ^ ((toAdd m₁).1 + (toAdd m₂).1) * t₂ ^ ((toAdd m₁).2 + (toAdd m₂).2) = _
    rw [zpow_add, zpow_add, mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, (hcomm.zpow_zpow (toAdd m₂).1 (toAdd m₁).2).eq, mul_assoc]

private theorem latticeLift_ofAdd_one_zero {G : Type*} [Group G] (t₁ t₂ : G)
    (hcomm : Commute t₁ t₂) :
    latticeLift t₁ t₂ hcomm (ofAdd (1, 0)) = t₁ := by simp [latticeLift]

private theorem latticeLift_ofAdd_zero_one {G : Type*} [Group G] (t₁ t₂ : G)
    (hcomm : Commute t₁ t₂) :
    latticeLift t₁ t₂ hcomm (ofAdd (0, 1)) = t₂ := by simp [latticeLift]

private theorem latticeHom_ext {G : Type*} [Group G]
    {f g : Multiplicative (ℤ × ℤ) →* G}
    (h10 : f (ofAdd (1, 0)) = g (ofAdd (1, 0)))
    (h01 : f (ofAdd (0, 1)) = g (ofAdd (0, 1))) : f = g := by
  refine DFunLike.ext f g fun m ↦ ?_
  have hm : m = (ofAdd ((1, 0) : ℤ × ℤ)) ^ (toAdd m).1 *
      (ofAdd ((0, 1) : ℤ × ℤ)) ^ (toAdd m).2 := by
    apply toAdd.injective; ext <;> simp
  rw [hm, map_mul, map_zpow, map_zpow, h10, h01, ← map_zpow g, ← map_zpow g, ← map_mul]

private def zmodLift {G : Type*} [Monoid G] (d : ℕ) [NeZero d] (r : G) (hr : r ^ d = 1) :
    Multiplicative (ZMod d) →* G where
  toFun k := r ^ (toAdd k).val
  map_one' := by simp
  map_mul' k₁ k₂ := TauCeti.pow_val_add hr (toAdd k₁) (toAdd k₂)

private theorem zmodLift_ofAdd_one {G : Type*} [Monoid G] (d : ℕ) [NeZero d] (r : G)
    (hr : r ^ d = 1) : zmodLift d r hr (ofAdd 1) = r :=
  TauCeti.pow_val_one hr

private theorem semidirectLift_compat {G : Type*} [Group G] {d : ℕ} [NeZero d]
    (R : AddAut (ℤ × ℤ))
    (act : Multiplicative (ZMod d) →* MulAut (Multiplicative (ℤ × ℤ)))
    (hact : ∀ (k : Multiplicative (ZMod d)) (p : ℤ × ℤ),
      act k (ofAdd p) = ofAdd (((toAdd k).val • R) p))
    (t₁ t₂ r : G) (hcomm : Commute t₁ t₂) (hr : r ^ d = 1)
    (hc1 : r * t₁ * r⁻¹ = latticeLift t₁ t₂ hcomm (ofAdd (R (1, 0))))
    (hc2 : r * t₂ * r⁻¹ = latticeLift t₁ t₂ hcomm (ofAdd (R (0, 1)))) :
    ∀ k : Multiplicative (ZMod d),
      (latticeLift t₁ t₂ hcomm).comp (act k).toMonoidHom =
        (MulAut.conj (zmodLift d r hr k)).toMonoidHom.comp (latticeLift t₁ t₂ hcomm) := by
  have step : ∀ φ : Multiplicative (ℤ × ℤ) →* G,
      (∀ p, φ (ofAdd (R p)) = r * φ (ofAdd p) * r⁻¹) →
      ∀ n : ℕ, ∀ p : ℤ × ℤ,
        φ (ofAdd (((n • R) : AddAut (ℤ × ℤ)) p)) = r ^ n * φ (ofAdd p) * (r ^ n)⁻¹ := by
    intro φ hφ n
    induction n with
    | zero => intro p; simp
    | succ n ih =>
      intro p
      rw [succ_nsmul', AddAut.add_apply, hφ, ih, pow_succ', mul_inv_rev]
      simp [mul_assoc]
  have hbase : ∀ p : ℤ × ℤ,
      latticeLift t₁ t₂ hcomm (ofAdd (R p)) =
        r * latticeLift t₁ t₂ hcomm (ofAdd p) * r⁻¹ := by
    let lhs := (latticeLift t₁ t₂ hcomm).comp (AddEquiv.toMultiplicative R).toMonoidHom
    let rhs := (MulAut.conj r).toMonoidHom.comp (latticeLift t₁ t₂ hcomm)
    have heq : lhs = rhs := latticeHom_ext
      (by simpa [lhs, rhs, latticeLift_ofAdd_one_zero] using hc1.symm)
      (by simpa [lhs, rhs, latticeLift_ofAdd_zero_one] using hc2.symm)
    exact fun p ↦ DFunLike.congr_fun heq (ofAdd p)
  intro k
  refine DFunLike.ext _ _ fun m ↦ ?_
  change latticeLift t₁ t₂ hcomm (act k (ofAdd (toAdd m))) =
    r ^ (toAdd k).val * latticeLift t₁ t₂ hcomm (ofAdd (toAdd m)) * (r ^ (toAdd k).val)⁻¹
  rw [hact]
  exact step (latticeLift t₁ t₂ hcomm) hbase (toAdd k).val (toAdd m)

/-! ### Explicit Wallpaper Semidirect Product Isomorphisms -/

/-- Commutativity of the translation basis elements `t₁ = x * y ^ 2` and `t₂ = y * x * y` inside
`TriangleGroup 3 3 3`. -/
theorem commute_translation_three_three_three :
    Commute (x 3 3 3 * y 3 3 3 ^ 2) (y 3 3 3 * x 3 3 3 * y 3 3 3) := by
  have hyx_5 : y 3 3 3 * x 3 3 3 * y 3 3 3 * x 3 3 3 * y 3 3 3 = x 3 3 3 ^ 2 := by
    have h1 : (y 3 3 3 * x 3 3 3 * y 3 3 3 * x 3 3 3 * y 3 3 3) * x 3 3 3 = 1 := by
      simpa [pow_succ, mul_assoc] using y_mul_x_pow 3 3 3
    have h3 : (x 3 3 3 ^ 2) * x 3 3 3 = 1 := by simpa [pow_succ] using x_pow 3 3 3
    exact (eq_inv_of_mul_eq_one_left h1).trans (eq_inv_of_mul_eq_one_left h3).symm
  calc
    (x 3 3 3 * y 3 3 3 ^ 2) * (y 3 3 3 * x 3 3 3 * y 3 3 3)
        = x 3 3 3 * (y 3 3 3 ^ 2 * y 3 3 3) * x 3 3 3 * y 3 3 3 := by simp [mul_assoc]
    _ = x 3 3 3 ^ 2 * y 3 3 3 := by rw [← pow_succ, y_pow 3 3 3, mul_one, ← sq]
    _ = (y 3 3 3 * x 3 3 3 * y 3 3 3 * x 3 3 3 * y 3 3 3) * y 3 3 3 := by rw [hyx_5]
    _ = (y 3 3 3 * x 3 3 3 * y 3 3 3) * (x 3 3 3 * y 3 3 3 ^ 2) := by simp [sq, mul_assoc]

private theorem wallpaper3_pow_three (u v : ℤ) :
    (⟨ofAdd (u, v), ofAdd 1⟩ : WallpaperGroup3) ^ 3 = 1 := by
  have h1 : (ZMod.val (1 : ZMod 3) • latticeRot3) (u, v) = (-v, u - v) := rfl
  have h2 : (ZMod.val ((1 : ZMod 3) + 1) • latticeRot3) (u, v) = (v - u, -u) := by
    change ((2 : ℕ) • latticeRot3) (u, v) = _; ext <;> simp [succ_nsmul, AddAut.add_apply]; omega
  change (⟨ofAdd (u, v), ofAdd 1⟩ : WallpaperGroup3) ^ (2 + 1) = 1
  rw [pow_add, pow_one, sq]
  ext
  · simp [← ofAdd_add, h1, h2]; omega
  · simp [← ofAdd_add, h1, h2]
  · change (1 + 1 + 1 : ZMod 3) = 0; decide

private def toWallpaper3 : TriangleGroup 3 3 3 →* WallpaperGroup3 :=
  lift ⟨ofAdd (1, 0), ofAdd 1⟩ ⟨ofAdd (0, 0), ofAdd 1⟩ ⟨ofAdd (1, 1), ofAdd 1⟩
    (wallpaper3_pow_three 1 0) (wallpaper3_pow_three 0 0) (wallpaper3_pow_three 1 1)
    (by
      have h1 : (ZMod.val (1 : ZMod 3) • latticeRot3) (0, 0) = (0, 0) := rfl
      have h2 : (ZMod.val ((1 : ZMod 3) + 1) • latticeRot3) (1, 0) = (-1, -1) := by
        change ((2 : ℕ) • latticeRot3) (1, 0) = _; ext <;> simp [succ_nsmul, AddAut.add_apply]
      ext
      · simp [← ofAdd_add, h1, h2]
      · simp [← ofAdd_add, h1, h2]
      · change (1 + 1 + 1 : ZMod 3) = 0; decide)

private theorem conj_y_t1_333 :
    y 3 3 3 * (x 3 3 3 * y 3 3 3 ^ 2) * (y 3 3 3)⁻¹ =
      latticeLift (x 3 3 3 * y 3 3 3 ^ 2) (y 3 3 3 * x 3 3 3 * y 3 3 3)
        commute_translation_three_three_three (ofAdd (latticeRot3 (1, 0))) := by
  have hy_inv : (y 3 3 3)⁻¹ = y 3 3 3 ^ 2 :=
    (eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using y_pow 3 3 3)).symm
  rw [latticeRot3_apply]; dsimp [latticeLift]
  rw [zpow_zero, one_mul, zpow_one, hy_inv]
  calc
    y 3 3 3 * (x 3 3 3 * y 3 3 3 ^ 2) * y 3 3 3 ^ 2
        = y 3 3 3 * x 3 3 3 * y 3 3 3 * (y 3 3 3 ^ 3) := by simp [pow_succ, mul_assoc]
    _ = y 3 3 3 * x 3 3 3 * y 3 3 3 := by rw [y_pow 3 3 3, mul_one]

private theorem conj_y_t2_333 :
    y 3 3 3 * (y 3 3 3 * x 3 3 3 * y 3 3 3) * (y 3 3 3)⁻¹ =
      latticeLift (x 3 3 3 * y 3 3 3 ^ 2) (y 3 3 3 * x 3 3 3 * y 3 3 3)
        commute_translation_three_three_three (ofAdd (latticeRot3 (0, 1))) := by
  have lhs_eq : y 3 3 3 * (y 3 3 3 * x 3 3 3 * y 3 3 3) * (y 3 3 3)⁻¹ = y 3 3 3 ^ 2 * x 3 3 3 := by
    simp [sq, mul_assoc]
  rw [lhs_eq, latticeRot3_apply]; dsimp [latticeLift]
  rw [zpow_neg_one, zpow_neg_one, ← mul_inv_rev]
  apply eq_inv_of_mul_eq_one_right
  calc
    ((y 3 3 3 * x 3 3 3 * y 3 3 3) * (x 3 3 3 * y 3 3 3 ^ 2)) * (y 3 3 3 ^ 2 * x 3 3 3)
        = ((x 3 3 3 * y 3 3 3 ^ 2) * (y 3 3 3 * x 3 3 3 * y 3 3 3)) * (y 3 3 3 ^ 2 * x 3 3 3) := by
          rw [commute_translation_three_three_three.eq]
    _ = x 3 3 3 * (y 3 3 3 ^ 3) * x 3 3 3 * (y 3 3 3 ^ 3) * x 3 3 3 := by
          simp [pow_succ, mul_assoc]
    _ = 1 := by rw [y_pow 3 3 3, mul_one, mul_one, ← sq, ← pow_succ, x_pow 3 3 3]

private def fromWallpaper3 : WallpaperGroup3 →* TriangleGroup 3 3 3 :=
  SemidirectProduct.lift
    (latticeLift (x 3 3 3 * y 3 3 3 ^ 2) (y 3 3 3 * x 3 3 3 * y 3 3 3)
      commute_translation_three_three_three)
    (zmodLift 3 (y 3 3 3) (y_pow 3 3 3))
    (semidirectLift_compat latticeRot3 wallpaperAct3 wallpaperAct3_apply
      (x 3 3 3 * y 3 3 3 ^ 2) (y 3 3 3 * x 3 3 3 * y 3 3 3) (y 3 3 3)
      commute_translation_three_three_three (y_pow 3 3 3) conj_y_t1_333 conj_y_t2_333)

/-- Explicit group isomorphism `Δ(3, 3, 3) ≃* (ℤ × ℤ) ⋊ (ℤ/3ℤ)` with the orientation-preserving
wallpaper group `p3`. -/
def equivWallpaper3 :
    TriangleGroup 3 3 3 ≃* Multiplicative (ℤ × ℤ) ⋊[wallpaperAct3] Multiplicative (ZMod 3) :=
  MonoidHom.toMulEquiv toWallpaper3 fromWallpaper3
    (by
      ext
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toWallpaper3, lift_x,
          SemidirectProduct.mk_eq_inl_mul_inr, map_mul, fromWallpaper3,
          SemidirectProduct.lift_inl, latticeLift_ofAdd_one_zero,
          SemidirectProduct.lift_inr, zmodLift_ofAdd_one]
        rw [mul_assoc, ← pow_succ, y_pow 3 3 3, mul_one]
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toWallpaper3, lift_y,
          SemidirectProduct.mk_eq_inl_mul_inr, map_mul, fromWallpaper3,
          SemidirectProduct.lift_inl, SemidirectProduct.lift_inr, zmodLift_ofAdd_one]
        simp [latticeLift])
    (SemidirectProduct.hom_ext
      (latticeHom_ext
        (by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromWallpaper3,
            SemidirectProduct.lift_inl, latticeLift_ofAdd_one_zero, map_mul, map_pow,
            toWallpaper3, lift_x, lift_y]
          have h1 : (ZMod.val (1 : ZMod 3) • latticeRot3) (0, 0) = (0, 0) := rfl
          ext
          · simp [sq, ← ofAdd_add, h1]
          · simp [sq, ← ofAdd_add, h1]
          · change (1 + (1 + 1) : ZMod 3) = 0; decide)
        (by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromWallpaper3,
            SemidirectProduct.lift_inl, latticeLift_ofAdd_zero_one, map_mul,
            toWallpaper3, lift_x, lift_y]
          have h1 : (ZMod.val (1 : ZMod 3) • latticeRot3) (1, 0) = (0, 1) := rfl
          have h2 : (ZMod.val ((1 : ZMod 3) + 1) • latticeRot3) (0, 0) = (0, 0) := map_zero _
          ext
          · simp [← ofAdd_add, h1, h2]
          · simp [← ofAdd_add, h1, h2]
          · change (1 + 1 + 1 : ZMod 3) = 0; decide))
      ((TauCeti.zmodMonoidHomEquiv 3 _).injective
        (Subtype.ext (by ext <;> simp [fromWallpaper3, zmodLift_ofAdd_one, toWallpaper3]))))

/-- Defining generator values of `equivWallpaper3` on `x 3 3 3` and `y 3 3 3`. -/
theorem equivWallpaper3_def :
    equivWallpaper3 (x 3 3 3) = ⟨ofAdd (1, 0), ofAdd 1⟩ ∧
      equivWallpaper3 (y 3 3 3) = ⟨ofAdd (0, 0), ofAdd 1⟩ :=
  ⟨lift_x .., lift_y ..⟩

/-- Image of the generator `x 3 3 3` under `equivWallpaper3`. -/
@[simp, grind =]
theorem equivWallpaper3_x : equivWallpaper3 (x 3 3 3) = ⟨ofAdd (1, 0), ofAdd 1⟩ := lift_x ..

/-- Image of the generator `y 3 3 3` under `equivWallpaper3`. -/
@[simp, grind =]
theorem equivWallpaper3_y : equivWallpaper3 (y 3 3 3) = ⟨ofAdd (0, 0), ofAdd 1⟩ := lift_y ..

/-- Image of the generator `z 3 3 3` under `equivWallpaper3`. -/
@[simp, grind =]
theorem equivWallpaper3_z : equivWallpaper3 (z 3 3 3) = ⟨ofAdd (1, 1), ofAdd 1⟩ := lift_z ..

/-- Inverse image of the first lattice basis vector `(1, 0)` under `equivWallpaper3.symm`. -/
@[simp, grind =]
theorem equivWallpaper3_symm_inl_one_zero :
    equivWallpaper3.symm (SemidirectProduct.inl (ofAdd (1, 0))) = x 3 3 3 * y 3 3 3 ^ 2 := by
  simp [equivWallpaper3, fromWallpaper3, latticeLift_ofAdd_one_zero]

/-- Inverse image of the second lattice basis vector `(0, 1)` under `equivWallpaper3.symm`. -/
@[simp, grind =]
theorem equivWallpaper3_symm_inl_zero_one :
    equivWallpaper3.symm (SemidirectProduct.inl (ofAdd (0, 1))) =
      y 3 3 3 * x 3 3 3 * y 3 3 3 := by
  simp [equivWallpaper3, fromWallpaper3, latticeLift_ofAdd_zero_one]

/-- Inverse image of the rotation generator `1 : ZMod 3` under `equivWallpaper3.symm`. -/
@[simp, grind =]
theorem equivWallpaper3_symm_inr_one :
    equivWallpaper3.symm (SemidirectProduct.inr (ofAdd 1)) = y 3 3 3 := by
  simp [equivWallpaper3, fromWallpaper3, zmodLift_ofAdd_one]

/-- Commutativity of the translation basis elements `t₁ = x * y ^ 2` and `t₂ = y * x * y` inside
`TriangleGroup 2 4 4`. -/
theorem commute_translation_two_four_four :
    Commute (x 2 4 4 * y 2 4 4 ^ 2) (y 2 4 4 * x 2 4 4 * y 2 4 4) := by
  have hx_inv : (x 2 4 4)⁻¹ = x 2 4 4 :=
    (eq_inv_of_mul_eq_one_left (by simpa [sq] using x_pow 2 4 4)).symm
  have hy_inv : (y 2 4 4)⁻¹ = y 2 4 4 ^ 3 :=
    (eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using y_pow 2 4 4)).symm
  have hy2_inv : (y 2 4 4 ^ 2)⁻¹ = y 2 4 4 ^ 2 :=
    (eq_inv_of_mul_eq_one_left (by simp [← pow_add])).symm
  rw [← commutatorElement_eq_one_iff_commute, commutatorElement_def]
  have ht1_inv : (x 2 4 4 * y 2 4 4 ^ 2)⁻¹ = y 2 4 4 ^ 2 * x 2 4 4 := by
    rw [mul_inv_rev, hy2_inv, hx_inv]
  have ht2_inv : (y 2 4 4 * x 2 4 4 * y 2 4 4)⁻¹ = y 2 4 4 ^ 3 * x 2 4 4 * y 2 4 4 ^ 3 := by
    rw [mul_inv_rev, mul_inv_rev, hy_inv, hx_inv, mul_assoc]
  have hxy3 : x 2 4 4 * y 2 4 4 ^ 3 = (y 2 4 4 * x 2 4 4)⁻¹ := by
    rw [mul_inv_rev, hx_inv, hy_inv]
  rw [ht1_inv, ht2_inv]
  calc
    (x 2 4 4 * y 2 4 4 ^ 2) * (y 2 4 4 * x 2 4 4 * y 2 4 4) * (y 2 4 4 ^ 2 * x 2 4 4) *
        (y 2 4 4 ^ 3 * x 2 4 4 * y 2 4 4 ^ 3)
        = (x 2 4 4 * y 2 4 4 ^ 3) ^ 4 := by simp [pow_succ, mul_assoc]
    _ = 1 := by rw [hxy3, inv_pow, y_mul_x_pow 2 4 4, inv_one]

private theorem wallpaper4_x_sq :
    (⟨ofAdd (1, 0), ofAdd 2⟩ : WallpaperGroup4) ^ 2 = 1 := by
  have h2 : (ZMod.val (2 : ZMod 4) • latticeRot4) (1, 0) = (-1, 0) := by
    change ((2 : ℕ) • latticeRot4) (1, 0) = _; ext <;> simp [succ_nsmul, AddAut.add_apply]
  rw [sq]; ext
  · simp [← ofAdd_add, h2]
  · simp [← ofAdd_add, h2]
  · change (2 + 2 : ZMod 4) = 0; decide

private theorem wallpaper4_pow_four (u v : ℤ) :
    (⟨ofAdd (u, v), ofAdd 1⟩ : WallpaperGroup4) ^ 4 = 1 := by
  have h1 : (ZMod.val (1 : ZMod 4) • latticeRot4) (u, v) = (-v, u) := rfl
  have h2 : (ZMod.val ((1 : ZMod 4) + 1) • latticeRot4) (u, v) = (-u, -v) := by
    change ((2 : ℕ) • latticeRot4) (u, v) = _; ext <;> simp [succ_nsmul, AddAut.add_apply]
  have h3 : (ZMod.val ((1 : ZMod 4) + 1 + 1) • latticeRot4) (u, v) = (v, -u) := by
    change ((3 : ℕ) • latticeRot4) (u, v) = _; ext <;> simp [succ_nsmul, AddAut.add_apply]
  change (⟨ofAdd (u, v), ofAdd 1⟩ : WallpaperGroup4) ^ (2 + 1 + 1) = 1
  rw [pow_add, pow_add, pow_one, sq]; ext
  · simp [← ofAdd_add, h1, h2, h3]
  · simp [← ofAdd_add, h1, h2, h3]
  · change (1 + 1 + 1 + 1 : ZMod 4) = 0; decide

private def toWallpaper4 : TriangleGroup 2 4 4 →* WallpaperGroup4 :=
  lift ⟨ofAdd (1, 0), ofAdd 2⟩ ⟨ofAdd (0, 0), ofAdd 1⟩ ⟨ofAdd (1, 0), ofAdd 1⟩
    wallpaper4_x_sq (wallpaper4_pow_four 0 0) (wallpaper4_pow_four 1 0)
    (by
      have h1 : (ZMod.val (1 : ZMod 4) • latticeRot4) (0, 0) = (0, 0) := rfl
      have h2 : (ZMod.val ((1 : ZMod 4) + 1) • latticeRot4) (1, 0) = (-1, 0) := by
        change ((2 : ℕ) • latticeRot4) (1, 0) = _; ext <;> simp [succ_nsmul, AddAut.add_apply]
      ext
      · simp [← ofAdd_add, h1, h2]
      · simp [← ofAdd_add, h1, h2]
      · change (1 + 1 + 2 : ZMod 4) = 0; decide)

private theorem conj_y_t1_244 :
    y 2 4 4 * (x 2 4 4 * y 2 4 4 ^ 2) * (y 2 4 4)⁻¹ =
      latticeLift (x 2 4 4 * y 2 4 4 ^ 2) (y 2 4 4 * x 2 4 4 * y 2 4 4)
        commute_translation_two_four_four (ofAdd (latticeRot4 (1, 0))) := by
  have hy_inv : (y 2 4 4)⁻¹ = y 2 4 4 ^ 3 :=
    (eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using y_pow 2 4 4)).symm
  rw [latticeRot4_apply]; dsimp [latticeLift]
  rw [zpow_zero, one_mul, zpow_one, hy_inv]
  calc
    y 2 4 4 * (x 2 4 4 * y 2 4 4 ^ 2) * y 2 4 4 ^ 3
        = y 2 4 4 * x 2 4 4 * y 2 4 4 * (y 2 4 4 ^ 4) := by simp [pow_succ, mul_assoc]
    _ = y 2 4 4 * x 2 4 4 * y 2 4 4 := by rw [y_pow 2 4 4, mul_one]

private theorem conj_y_t2_244 :
    y 2 4 4 * (y 2 4 4 * x 2 4 4 * y 2 4 4) * (y 2 4 4)⁻¹ =
      latticeLift (x 2 4 4 * y 2 4 4 ^ 2) (y 2 4 4 * x 2 4 4 * y 2 4 4)
        commute_translation_two_four_four (ofAdd (latticeRot4 (0, 1))) := by
  have lhs_eq : y 2 4 4 * (y 2 4 4 * x 2 4 4 * y 2 4 4) * (y 2 4 4)⁻¹ = y 2 4 4 ^ 2 * x 2 4 4 := by
    simp [sq, mul_assoc]
  rw [lhs_eq, latticeRot4_apply]; dsimp [latticeLift]
  rw [zpow_zero, mul_one, zpow_neg_one]
  apply eq_inv_of_mul_eq_one_right
  calc
    (x 2 4 4 * y 2 4 4 ^ 2) * (y 2 4 4 ^ 2 * x 2 4 4)
        = x 2 4 4 * (y 2 4 4 ^ 4) * x 2 4 4 := by simp [pow_succ, mul_assoc]
    _ = 1 := by rw [y_pow 2 4 4, mul_one, ← sq, x_pow 2 4 4]

private def fromWallpaper4 : WallpaperGroup4 →* TriangleGroup 2 4 4 :=
  SemidirectProduct.lift
    (latticeLift (x 2 4 4 * y 2 4 4 ^ 2) (y 2 4 4 * x 2 4 4 * y 2 4 4)
      commute_translation_two_four_four)
    (zmodLift 4 (y 2 4 4) (y_pow 2 4 4))
    (semidirectLift_compat latticeRot4 wallpaperAct4 wallpaperAct4_apply
      (x 2 4 4 * y 2 4 4 ^ 2) (y 2 4 4 * x 2 4 4 * y 2 4 4) (y 2 4 4)
      commute_translation_two_four_four (y_pow 2 4 4) conj_y_t1_244 conj_y_t2_244)

/-- Explicit group isomorphism `Δ(2, 4, 4) ≃* (ℤ × ℤ) ⋊ (ℤ/4ℤ)` with the orientation-preserving
wallpaper group `p4`. -/
def equivWallpaper4 :
    TriangleGroup 2 4 4 ≃* Multiplicative (ℤ × ℤ) ⋊[wallpaperAct4] Multiplicative (ZMod 4) :=
  MonoidHom.toMulEquiv toWallpaper4 fromWallpaper4
    (by
      ext
      · have hz2 : zmodLift 4 (y 2 4 4) (y_pow 2 4 4) (ofAdd 2) = y 2 4 4 ^ 2 := rfl
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toWallpaper4, lift_x,
          SemidirectProduct.mk_eq_inl_mul_inr, map_mul, fromWallpaper4,
          SemidirectProduct.lift_inl, latticeLift_ofAdd_one_zero,
          SemidirectProduct.lift_inr, hz2]
        rw [mul_assoc, ← pow_add, y_pow 2 4 4, mul_one]
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toWallpaper4, lift_y,
          SemidirectProduct.mk_eq_inl_mul_inr, map_mul, fromWallpaper4,
          SemidirectProduct.lift_inl, SemidirectProduct.lift_inr, zmodLift_ofAdd_one]
        simp [latticeLift])
    (SemidirectProduct.hom_ext
      (latticeHom_ext
        (by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromWallpaper4,
            SemidirectProduct.lift_inl, latticeLift_ofAdd_one_zero, map_mul, map_pow,
            toWallpaper4, lift_x, lift_y]
          have h1 : (ZMod.val (1 : ZMod 4) • latticeRot4) (0, 0) = (0, 0) := rfl
          have h2 : (ZMod.val (2 : ZMod 4) • latticeRot4) (0, 0) = (0, 0) := map_zero _
          ext
          · simp [sq, ← ofAdd_add, h1, h2]
          · simp [sq, ← ofAdd_add, h1, h2]
          · change (2 + (1 + 1) : ZMod 4) = 0; decide)
        (by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromWallpaper4,
            SemidirectProduct.lift_inl, latticeLift_ofAdd_zero_one, map_mul,
            toWallpaper4, lift_x, lift_y]
          have h1 : (ZMod.val (1 : ZMod 4) • latticeRot4) (1, 0) = (0, 1) := rfl
          have h3 : (ZMod.val ((1 : ZMod 4) + 2) • latticeRot4) (0, 0) = (0, 0) := map_zero _
          ext
          · simp [← ofAdd_add, h1, h3]
          · simp [← ofAdd_add, h1, h3]
          · change (1 + 2 + 1 : ZMod 4) = 0; decide))
      ((TauCeti.zmodMonoidHomEquiv 4 _).injective
        (Subtype.ext (by ext <;> simp [fromWallpaper4, zmodLift_ofAdd_one, toWallpaper4]))))

/-- Defining generator values of `equivWallpaper4` on `x 2 4 4` and `y 2 4 4`. -/
theorem equivWallpaper4_def :
    equivWallpaper4 (x 2 4 4) = ⟨ofAdd (1, 0), ofAdd 2⟩ ∧
      equivWallpaper4 (y 2 4 4) = ⟨ofAdd (0, 0), ofAdd 1⟩ :=
  ⟨lift_x .., lift_y ..⟩

/-- Image of the generator `x 2 4 4` under `equivWallpaper4`. -/
@[simp, grind =]
theorem equivWallpaper4_x : equivWallpaper4 (x 2 4 4) = ⟨ofAdd (1, 0), ofAdd 2⟩ := lift_x ..

/-- Image of the generator `y 2 4 4` under `equivWallpaper4`. -/
@[simp, grind =]
theorem equivWallpaper4_y : equivWallpaper4 (y 2 4 4) = ⟨ofAdd (0, 0), ofAdd 1⟩ := lift_y ..

/-- Image of the generator `z 2 4 4` under `equivWallpaper4`. -/
@[simp, grind =]
theorem equivWallpaper4_z : equivWallpaper4 (z 2 4 4) = ⟨ofAdd (1, 0), ofAdd 1⟩ := lift_z ..

/-- Inverse image of the first lattice basis vector `(1, 0)` under `equivWallpaper4.symm`. -/
@[simp, grind =]
theorem equivWallpaper4_symm_inl_one_zero :
    equivWallpaper4.symm (SemidirectProduct.inl (ofAdd (1, 0))) = x 2 4 4 * y 2 4 4 ^ 2 := by
  simp [equivWallpaper4, fromWallpaper4, latticeLift_ofAdd_one_zero]

/-- Inverse image of the second lattice basis vector `(0, 1)` under `equivWallpaper4.symm`. -/
@[simp, grind =]
theorem equivWallpaper4_symm_inl_zero_one :
    equivWallpaper4.symm (SemidirectProduct.inl (ofAdd (0, 1))) =
      y 2 4 4 * x 2 4 4 * y 2 4 4 := by
  simp [equivWallpaper4, fromWallpaper4, latticeLift_ofAdd_zero_one]

/-- Inverse image of the rotation generator `1 : ZMod 4` under `equivWallpaper4.symm`. -/
@[simp, grind =]
theorem equivWallpaper4_symm_inr_one :
    equivWallpaper4.symm (SemidirectProduct.inr (ofAdd 1)) = y 2 4 4 := by
  simp [equivWallpaper4, fromWallpaper4, zmodLift_ofAdd_one]

private theorem x_mul_z_mul_x_236 :
    x 2 3 6 * z 2 3 6 * x 2 3 6 = (z 2 3 6)⁻¹ * x 2 3 6 * (z 2 3 6)⁻¹ := by
  have hx_inv : (x 2 3 6)⁻¹ = x 2 3 6 :=
    (eq_inv_of_mul_eq_one_left (by simpa [sq] using x_pow 2 3 6)).symm
  have hy_inv : (y 2 3 6)⁻¹ = x 2 3 6 * z 2 3 6 := by
    symm; apply eq_inv_of_mul_eq_one_right
    calc
      y 2 3 6 * (x 2 3 6 * z 2 3 6)
          = (z 2 3 6)⁻¹ * (z 2 3 6 * y 2 3 6 * x 2 3 6) * z 2 3 6 := by simp [mul_assoc]
      _ = 1 := by rw [z_mul_y_mul_x 2 3 6, mul_one, inv_mul_cancel]
  have hxz3 : (x 2 3 6 * z 2 3 6) ^ 3 = 1 := by rw [← hy_inv, inv_pow, y_pow 2 3 6, inv_one]
  have h1 : (x 2 3 6 * z 2 3 6 * x 2 3 6) * (z 2 3 6 * x 2 3 6 * z 2 3 6) = 1 := by
    simpa [pow_succ, mul_assoc] using hxz3
  rw [eq_inv_of_mul_eq_one_left h1, mul_inv_rev, mul_inv_rev, hx_inv, mul_assoc]

private theorem inv_t1_236 : (x 2 3 6 * z 2 3 6 ^ 3)⁻¹ = z 2 3 6 ^ 3 * x 2 3 6 := by
  have hx_inv : (x 2 3 6)⁻¹ = x 2 3 6 :=
    (eq_inv_of_mul_eq_one_left (by simpa [sq] using x_pow 2 3 6)).symm
  have hz3_inv : (z 2 3 6 ^ 3)⁻¹ = z 2 3 6 ^ 3 :=
    (eq_inv_of_mul_eq_one_left (by simp [← pow_add])).symm
  rw [mul_inv_rev, hz3_inv, hx_inv]

/-- Commutativity of the translation basis elements `t₁ = x * z ^ 3` and `t₂ = z * x * z ^ 2` inside
`TriangleGroup 2 3 6`. -/
theorem commute_translation_two_three_six :
    Commute (x 2 3 6 * z 2 3 6 ^ 3) (z 2 3 6 * x 2 3 6 * z 2 3 6 ^ 2) := by
  have hrel1 : (x 2 3 6 * z 2 3 6 ^ 3)⁻¹ * (z 2 3 6 * x 2 3 6 * z 2 3 6 ^ 2) =
      z 2 3 6 ^ 2 * x 2 3 6 * z 2 3 6 := by
    calc
      (x 2 3 6 * z 2 3 6 ^ 3)⁻¹ * (z 2 3 6 * x 2 3 6 * z 2 3 6 ^ 2)
          = z 2 3 6 ^ 3 * (x 2 3 6 * z 2 3 6 * x 2 3 6) * z 2 3 6 ^ 2 := by
            rw [inv_t1_236]; simp [mul_assoc]
      _ = z 2 3 6 ^ 3 * ((z 2 3 6)⁻¹ * x 2 3 6 * (z 2 3 6)⁻¹) * z 2 3 6 ^ 2 := by
            rw [x_mul_z_mul_x_236]
      _ = z 2 3 6 ^ 2 * x 2 3 6 * z 2 3 6 := by simp [pow_succ, mul_assoc]
  have hrel2 : (z 2 3 6 ^ 2 * x 2 3 6 * z 2 3 6) * (x 2 3 6 * z 2 3 6 ^ 3) =
      z 2 3 6 * x 2 3 6 * z 2 3 6 ^ 2 := by
    calc
      (z 2 3 6 ^ 2 * x 2 3 6 * z 2 3 6) * (x 2 3 6 * z 2 3 6 ^ 3)
          = z 2 3 6 ^ 2 * (x 2 3 6 * z 2 3 6 * x 2 3 6) * z 2 3 6 ^ 3 := by simp [mul_assoc]
      _ = z 2 3 6 ^ 2 * ((z 2 3 6)⁻¹ * x 2 3 6 * (z 2 3 6)⁻¹) * z 2 3 6 ^ 3 := by
            rw [x_mul_z_mul_x_236]
      _ = z 2 3 6 * x 2 3 6 * z 2 3 6 ^ 2 := by simp [pow_succ, mul_assoc]
  exact Commute.inv_left_iff.mp (hrel1.trans (eq_mul_inv_of_mul_eq hrel2))

private theorem wallpaper6_x_sq :
    (⟨ofAdd (1, 0), ofAdd 3⟩ : WallpaperGroup6) ^ 2 = 1 := by
  have h3 : (ZMod.val (3 : ZMod 6) • latticeRot6) (1, 0) = (-1, 0) := by
    change ((3 : ℕ) • latticeRot6) (1, 0) = _; ext <;> simp [succ_nsmul, AddAut.add_apply]
  rw [sq]; ext
  · simp [← ofAdd_add, h3]
  · simp [← ofAdd_add, h3]
  · change (3 + 3 : ZMod 6) = 0; decide

private theorem wallpaper6_y_cube :
    (⟨ofAdd (1, -1), ofAdd 2⟩ : WallpaperGroup6) ^ 3 = 1 := by
  have h2 : (ZMod.val (2 : ZMod 6) • latticeRot6) (1, -1) = (0, 1) := by
    change ((2 : ℕ) • latticeRot6) (1, -1) = _; ext <;> simp [succ_nsmul, AddAut.add_apply]
  have h4 : (ZMod.val ((2 : ZMod 6) + 2) • latticeRot6) (1, -1) = (-1, 0) := by
    change ((4 : ℕ) • latticeRot6) (1, -1) = _; ext <;> simp [succ_nsmul, AddAut.add_apply]
  change (⟨ofAdd (1, -1), ofAdd 2⟩ : WallpaperGroup6) ^ (2 + 1) = 1
  rw [pow_add, pow_one, sq]; ext
  · simp [← ofAdd_add, h2, h4]
  · simp [← ofAdd_add, h2, h4]
  · change (2 + 2 + 2 : ZMod 6) = 0; decide

private theorem wallpaper6_z_pow_six :
    (⟨ofAdd (0, 0), ofAdd 1⟩ : WallpaperGroup6) ^ 6 = 1 := by
  change (SemidirectProduct.inr (ofAdd 1) : WallpaperGroup6) ^ 6 = 1
  rw [← map_pow]
  have h6 : (ofAdd (1 : ZMod 6)) ^ 6 = 1 := by decide
  rw [h6, map_one]

private def toWallpaper6 : TriangleGroup 2 3 6 →* WallpaperGroup6 :=
  lift ⟨ofAdd (1, 0), ofAdd 3⟩ ⟨ofAdd (1, -1), ofAdd 2⟩ ⟨ofAdd (0, 0), ofAdd 1⟩
    wallpaper6_x_sq wallpaper6_y_cube wallpaper6_z_pow_six
    (by
      have h1 : (ZMod.val (1 : ZMod 6) • latticeRot6) (1, -1) = (1, 0) := by
        change ((1 : ℕ) • latticeRot6) (1, -1) = _; ext <;> simp
      have h3 : (ZMod.val ((1 : ZMod 6) + 2) • latticeRot6) (1, 0) = (-1, 0) := by
        change ((3 : ℕ) • latticeRot6) (1, 0) = _; ext <;> simp [succ_nsmul, AddAut.add_apply]
      ext
      · simp [← ofAdd_add, h1, h3]
      · simp [← ofAdd_add, h1, h3]
      · change (1 + 2 + 3 : ZMod 6) = 0; decide)

private theorem conj_z_t1_236 :
    z 2 3 6 * (x 2 3 6 * z 2 3 6 ^ 3) * (z 2 3 6)⁻¹ =
      latticeLift (x 2 3 6 * z 2 3 6 ^ 3) (z 2 3 6 * x 2 3 6 * z 2 3 6 ^ 2)
        commute_translation_two_three_six (ofAdd (latticeRot6 (1, 0))) := by
  rw [latticeRot6_apply]; dsimp [latticeLift]
  rw [zpow_zero, one_mul, zpow_one]; simp [pow_succ, mul_assoc]

private theorem conj_z_t2_236 :
    z 2 3 6 * (z 2 3 6 * x 2 3 6 * z 2 3 6 ^ 2) * (z 2 3 6)⁻¹ =
      latticeLift (x 2 3 6 * z 2 3 6 ^ 3) (z 2 3 6 * x 2 3 6 * z 2 3 6 ^ 2)
        commute_translation_two_three_six (ofAdd (latticeRot6 (0, 1))) := by
  rw [latticeRot6_apply]; dsimp [latticeLift]
  rw [zpow_neg_one, zpow_one, inv_t1_236]
  calc
    z 2 3 6 * (z 2 3 6 * x 2 3 6 * z 2 3 6 ^ 2) * (z 2 3 6)⁻¹
        = z 2 3 6 ^ 2 * x 2 3 6 * z 2 3 6 := by simp [sq, mul_assoc]
    _ = z 2 3 6 ^ 3 * ((z 2 3 6)⁻¹ * x 2 3 6 * (z 2 3 6)⁻¹) * z 2 3 6 ^ 2 := by
          simp [pow_succ, mul_assoc]
    _ = z 2 3 6 ^ 3 * (x 2 3 6 * z 2 3 6 * x 2 3 6) * z 2 3 6 ^ 2 := by rw [← x_mul_z_mul_x_236]
    _ = z 2 3 6 ^ 3 * x 2 3 6 * (z 2 3 6 * x 2 3 6 * z 2 3 6 ^ 2) := by simp [mul_assoc]

private def fromWallpaper6 : WallpaperGroup6 →* TriangleGroup 2 3 6 :=
  SemidirectProduct.lift
    (latticeLift (x 2 3 6 * z 2 3 6 ^ 3) (z 2 3 6 * x 2 3 6 * z 2 3 6 ^ 2)
      commute_translation_two_three_six)
    (zmodLift 6 (z 2 3 6) (z_pow 2 3 6))
    (semidirectLift_compat latticeRot6 wallpaperAct6 wallpaperAct6_apply
      (x 2 3 6 * z 2 3 6 ^ 3) (z 2 3 6 * x 2 3 6 * z 2 3 6 ^ 2) (z 2 3 6)
      commute_translation_two_three_six (z_pow 2 3 6) conj_z_t1_236 conj_z_t2_236)

/-- Explicit group isomorphism `Δ(2, 3, 6) ≃* (ℤ × ℤ) ⋊ (ℤ/6ℤ)` with the orientation-preserving
wallpaper group `p6`. -/
def equivWallpaper6 :
    TriangleGroup 2 3 6 ≃* Multiplicative (ℤ × ℤ) ⋊[wallpaperAct6] Multiplicative (ZMod 6) :=
  MonoidHom.toMulEquiv toWallpaper6 fromWallpaper6
    (by
      have hcomp_x : fromWallpaper6 (toWallpaper6 (x 2 3 6)) = x 2 3 6 := by
        have hz3 : zmodLift 6 (z 2 3 6) (z_pow 2 3 6) (ofAdd 3) = z 2 3 6 ^ 3 := rfl
        simp only [toWallpaper6, lift_x, SemidirectProduct.mk_eq_inl_mul_inr, map_mul,
          fromWallpaper6, SemidirectProduct.lift_inl, latticeLift_ofAdd_one_zero,
          SemidirectProduct.lift_inr, hz3]
        rw [mul_assoc, ← pow_add, z_pow 2 3 6, mul_one]
      have hcomp_z : fromWallpaper6 (toWallpaper6 (z 2 3 6)) = z 2 3 6 := by
        simp only [toWallpaper6, lift_z, SemidirectProduct.mk_eq_inl_mul_inr, map_mul,
          fromWallpaper6, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr,
          zmodLift_ofAdd_one]
        simp [latticeLift]
      ext
      · exact hcomp_x
      · have hy_eq : y 2 3 6 = (z 2 3 6)⁻¹ * (x 2 3 6)⁻¹ := by
          have h1 : z 2 3 6 * y 2 3 6 = (x 2 3 6)⁻¹ :=
            eq_inv_of_mul_eq_one_left (z_mul_y_mul_x 2 3 6)
          calc
            y 2 3 6 = (z 2 3 6)⁻¹ * (z 2 3 6 * y 2 3 6) := by simp
            _ = (z 2 3 6)⁻¹ * (x 2 3 6)⁻¹ := by rw [h1]
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hy_eq, map_mul, map_inv,
          hcomp_x, hcomp_z])
    (SemidirectProduct.hom_ext
      (latticeHom_ext
        (by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromWallpaper6,
            SemidirectProduct.lift_inl, latticeLift_ofAdd_one_zero, map_mul, map_pow,
            toWallpaper6, lift_x, lift_z]
          have h1 : (ZMod.val (1 : ZMod 6) • latticeRot6) (0, 0) = (0, 0) := rfl
          have h2 : (ZMod.val ((1 : ZMod 6) + 1) • latticeRot6) (0, 0) = (0, 0) := map_zero _
          have h3 : (ZMod.val (3 : ZMod 6) • latticeRot6) (0, 0) = (0, 0) := map_zero _
          ext
          · simp [pow_succ, ← ofAdd_add, h1, h2, h3]
          · simp [pow_succ, ← ofAdd_add, h1, h2, h3]
          · change (3 + (1 + 1 + 1) : ZMod 6) = 0; decide)
        (by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromWallpaper6,
            SemidirectProduct.lift_inl, latticeLift_ofAdd_zero_one, map_mul, map_pow,
            toWallpaper6, lift_x, lift_z]
          have h1 : (ZMod.val (1 : ZMod 6) • latticeRot6) (1, 0) = (0, 1) := rfl
          have h10 : (ZMod.val (1 : ZMod 6) • latticeRot6) (0, 0) = (0, 0) := rfl
          have h4 : (ZMod.val ((1 : ZMod 6) + 3) • latticeRot6) (0, 0) = (0, 0) := map_zero _
          ext
          · simp [sq, ← ofAdd_add, h1, h10, h4]
          · simp [sq, ← ofAdd_add, h1, h10, h4]
          · change (1 + 3 + (1 + 1) : ZMod 6) = 0; decide))
      ((TauCeti.zmodMonoidHomEquiv 6 _).injective
        (Subtype.ext (by ext <;> simp [fromWallpaper6, zmodLift_ofAdd_one, toWallpaper6]))))

/-- Defining generator values of `equivWallpaper6` on `x 2 3 6` and `y 2 3 6`. -/
theorem equivWallpaper6_def :
    equivWallpaper6 (x 2 3 6) = ⟨ofAdd (1, 0), ofAdd 3⟩ ∧
      equivWallpaper6 (y 2 3 6) = ⟨ofAdd (1, -1), ofAdd 2⟩ :=
  ⟨lift_x .., lift_y ..⟩

/-- Image of the generator `x 2 3 6` under `equivWallpaper6`. -/
@[simp, grind =]
theorem equivWallpaper6_x : equivWallpaper6 (x 2 3 6) = ⟨ofAdd (1, 0), ofAdd 3⟩ := lift_x ..

/-- Image of the generator `y 2 3 6` under `equivWallpaper6`. -/
@[simp, grind =]
theorem equivWallpaper6_y : equivWallpaper6 (y 2 3 6) = ⟨ofAdd (1, -1), ofAdd 2⟩ := lift_y ..

/-- Image of the generator `z 2 3 6` under `equivWallpaper6`. -/
@[simp, grind =]
theorem equivWallpaper6_z : equivWallpaper6 (z 2 3 6) = ⟨ofAdd (0, 0), ofAdd 1⟩ := lift_z ..

/-- Inverse image of the first lattice basis vector `(1, 0)` under `equivWallpaper6.symm`. -/
@[simp, grind =]
theorem equivWallpaper6_symm_inl_one_zero :
    equivWallpaper6.symm (SemidirectProduct.inl (ofAdd (1, 0))) = x 2 3 6 * z 2 3 6 ^ 3 := by
  simp [equivWallpaper6, fromWallpaper6, latticeLift_ofAdd_one_zero]

/-- Inverse image of the second lattice basis vector `(0, 1)` under `equivWallpaper6.symm`. -/
@[simp, grind =]
theorem equivWallpaper6_symm_inl_zero_one :
    equivWallpaper6.symm (SemidirectProduct.inl (ofAdd (0, 1))) =
      z 2 3 6 * x 2 3 6 * z 2 3 6 ^ 2 := by
  simp [equivWallpaper6, fromWallpaper6, latticeLift_ofAdd_zero_one]

/-- Inverse image of the rotation generator `1 : ZMod 6` under `equivWallpaper6.symm`. -/
@[simp, grind =]
theorem equivWallpaper6_symm_inr_one :
    equivWallpaper6.symm (SemidirectProduct.inr (ofAdd 1)) = z 2 3 6 := by
  simp [equivWallpaper6, fromWallpaper6, zmodLift_ofAdd_one]

/-! ### Unified Euclidean Signature Wallpaper Isomorphism -/

/-- The rotation order `d = Nat.lcm (Nat.lcm a b) c` of any Euclidean signature `(a, b, c)` is
`3`, `4`, or `6`, and in particular strictly positive. -/
theorem lcm_pos_of_isEuclideanSignature {a b c : ℕ} (h : IsEuclideanSignature a b c) :
    0 < Nat.lcm (Nat.lcm a b) c := by
  rcases (isEuclideanSignature_rows_iff a b c).mp h with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

/-- Planar lattice rotation automorphism `R_d ∈ AddAut (ℤ × ℤ)` selected by signature parameters
`(a, b)`: `latticeRot3` when `a = 3`, `latticeRot4` when `a ≠ 3 ∧ b = 4`, and `latticeRot6`
otherwise (agreeing with `R_3, R_4, R_6` on the three Euclidean signatures `(3, 3, 3)`,
`(2, 4, 4)`, and `(2, 3, 6)`). -/
def latticeRotOfSignature (a b : ℕ) : AddAut (ℤ × ℤ) :=
  if a = 3 then latticeRot3 else if b = 4 then latticeRot4 else latticeRot6

/-- Defining branch formula for `latticeRotOfSignature a b`. -/
theorem latticeRotOfSignature_def (a b : ℕ) :
    latticeRotOfSignature a b =
      if a = 3 then latticeRot3 else if b = 4 then latticeRot4 else latticeRot6 := (rfl)

/-- Specialization of `latticeRotOfSignature` at `(3, 3)` to `latticeRot3`. -/
@[simp, grind =]
theorem latticeRotOfSignature_three_three : latticeRotOfSignature 3 3 = latticeRot3 := (rfl)

/-- Specialization of `latticeRotOfSignature` at `(2, 4)` to `latticeRot4`. -/
@[simp, grind =]
theorem latticeRotOfSignature_two_four : latticeRotOfSignature 2 4 = latticeRot4 := (rfl)

/-- Specialization of `latticeRotOfSignature` at `(2, 3)` to `latticeRot6`. -/
@[simp, grind =]
theorem latticeRotOfSignature_two_three : latticeRotOfSignature 2 3 = latticeRot6 := (rfl)

/-- For any Euclidean signature `h : IsEuclideanSignature a b c`, `latticeRotOfSignature a b` has
additive order dividing `Nat.lcm (Nat.lcm a b) c`. -/
theorem latticeRotOfSignature_nsmul_lcm {a b c : ℕ} (h : IsEuclideanSignature a b c) :
    Nat.lcm (Nat.lcm a b) c • latticeRotOfSignature a b = 0 := by
  rcases (isEuclideanSignature_rows_iff a b c).mp h with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact latticeRot3_nsmul_three
  · exact latticeRot4_nsmul_four
  · exact latticeRot6_nsmul_six

/-- Unified wallpaper rotation action
`Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c)) →* MulAut (Multiplicative (ℤ × ℤ))` for any
Euclidean signature `h : IsEuclideanSignature a b c`. -/
def wallpaperActOfEuclidean {a b c : ℕ} (h : IsEuclideanSignature a b c) :
    Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c)) →* MulAut (Multiplicative (ℤ × ℤ)) :=
  liftZModAddAut (Nat.lcm (Nat.lcm a b) c) (latticeRotOfSignature a b)
    (latticeRotOfSignature_nsmul_lcm h)

/-- Evaluation of `wallpaperActOfEuclidean h k` on `ofAdd p`. -/
@[simp, grind =]
theorem wallpaperActOfEuclidean_apply {a b c : ℕ} (h : IsEuclideanSignature a b c)
    (k : Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c))) (p : ℤ × ℤ) :
    wallpaperActOfEuclidean h k (ofAdd p) =
      ofAdd (((toAdd k).val • latticeRotOfSignature a b) p) := by
  have : NeZero (Nat.lcm (Nat.lcm a b) c) := ⟨(lcm_pos_of_isEuclideanSignature h).ne'⟩
  exact liftZModAddAut_apply _ _ _ k p

/-- Specialization of `wallpaperActOfEuclidean` at `(3, 3, 3)` to `wallpaperAct3`. -/
@[simp, grind =]
theorem wallpaperActOfEuclidean_three_three_three (h : IsEuclideanSignature 3 3 3) :
    wallpaperActOfEuclidean h = wallpaperAct3 := (rfl)

/-- Specialization of `wallpaperActOfEuclidean` at `(2, 4, 4)` to `wallpaperAct4`. -/
@[simp, grind =]
theorem wallpaperActOfEuclidean_two_four_four (h : IsEuclideanSignature 2 4 4) :
    wallpaperActOfEuclidean h = wallpaperAct4 := (rfl)

/-- Specialization of `wallpaperActOfEuclidean` at `(2, 3, 6)` to `wallpaperAct6`. -/
@[simp, grind =]
theorem wallpaperActOfEuclidean_two_three_six (h : IsEuclideanSignature 2 3 6) :
    wallpaperActOfEuclidean h = wallpaperAct6 := (rfl)

/-- Unified semidirect product isomorphism
`Δ(a, b, c) ≃* Multiplicative (ℤ × ℤ) ⋊ Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c))` for any
Euclidean signature `h : IsEuclideanSignature a b c`. -/
def equivWallpaperOfEuclidean {a b c : ℕ} (h : IsEuclideanSignature a b c) :
    TriangleGroup a b c ≃*
      Multiplicative (ℤ × ℤ) ⋊[wallpaperActOfEuclidean h]
        Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c)) :=
  if h3 : (a, b, c) = (3, 3, 3) then
    by
      rcases Prod.mk.inj h3 with ⟨rfl, hbc⟩
      rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
      exact equivWallpaper3.trans
        (SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _)
          (fun _ ↦ by rw [wallpaperActOfEuclidean_three_three_three h]; rfl))
  else if h4 : (a, b, c) = (2, 4, 4) then
    by
      rcases Prod.mk.inj h4 with ⟨rfl, hbc⟩
      rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
      exact equivWallpaper4.trans
        (SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _)
          (fun _ ↦ by rw [wallpaperActOfEuclidean_two_four_four h]; rfl))
  else
    by
      have h6 : (a, b, c) = (2, 3, 6) := by
        rcases (isEuclideanSignature_rows_iff a b c).mp h with h' | h' | h'
        · exact absurd h' h3
        · exact absurd h' h4
        · exact h'
      rcases Prod.mk.inj h6 with ⟨rfl, hbc⟩
      rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
      exact equivWallpaper6.trans
        (SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _)
          (fun _ ↦ by rw [wallpaperActOfEuclidean_two_three_six h]; rfl))

/-- Lattice component of `equivWallpaperOfEuclidean` at `(3, 3, 3)` agrees with
`equivWallpaper3`. -/
@[simp, grind =]
theorem equivWallpaperOfEuclidean_three_three_three_left (h : IsEuclideanSignature 3 3 3)
    (g : TriangleGroup 3 3 3) :
    (equivWallpaperOfEuclidean h g).left = (equivWallpaper3 g).left := by
  simp only [equivWallpaperOfEuclidean]; rfl

/-- Rotation component of `equivWallpaperOfEuclidean` at `(3, 3, 3)` agrees with
`equivWallpaper3`. -/
@[simp, grind =]
theorem equivWallpaperOfEuclidean_three_three_three_right (h : IsEuclideanSignature 3 3 3)
    (g : TriangleGroup 3 3 3) :
    (equivWallpaperOfEuclidean h g).right = (equivWallpaper3 g).right := by
  simp only [equivWallpaperOfEuclidean]; rfl

/-- Lattice component of `equivWallpaperOfEuclidean` at `(2, 4, 4)` agrees with
`equivWallpaper4`. -/
@[simp, grind =]
theorem equivWallpaperOfEuclidean_two_four_four_left (h : IsEuclideanSignature 2 4 4)
    (g : TriangleGroup 2 4 4) :
    (equivWallpaperOfEuclidean h g).left = (equivWallpaper4 g).left := by
  simp only [equivWallpaperOfEuclidean]; rfl

/-- Rotation component of `equivWallpaperOfEuclidean` at `(2, 4, 4)` agrees with
`equivWallpaper4`. -/
@[simp, grind =]
theorem equivWallpaperOfEuclidean_two_four_four_right (h : IsEuclideanSignature 2 4 4)
    (g : TriangleGroup 2 4 4) :
    (equivWallpaperOfEuclidean h g).right = (equivWallpaper4 g).right := by
  simp only [equivWallpaperOfEuclidean]; rfl

/-- Lattice component of `equivWallpaperOfEuclidean` at `(2, 3, 6)` agrees with
`equivWallpaper6`. -/
@[simp, grind =]
theorem equivWallpaperOfEuclidean_two_three_six_left (h : IsEuclideanSignature 2 3 6)
    (g : TriangleGroup 2 3 6) :
    (equivWallpaperOfEuclidean h g).left = (equivWallpaper6 g).left := by
  simp only [equivWallpaperOfEuclidean]; rfl

/-- Rotation component of `equivWallpaperOfEuclidean` at `(2, 3, 6)` agrees with
`equivWallpaper6`. -/
@[simp, grind =]
theorem equivWallpaperOfEuclidean_two_three_six_right (h : IsEuclideanSignature 2 3 6)
    (g : TriangleGroup 2 3 6) :
    (equivWallpaperOfEuclidean h g).right = (equivWallpaper6 g).right := by
  simp only [equivWallpaperOfEuclidean]; rfl

end TauCeti.TriangleGroup

end
