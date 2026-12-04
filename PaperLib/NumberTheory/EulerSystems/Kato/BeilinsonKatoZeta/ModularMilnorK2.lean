/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta.AlgebraicSiegelUnits
public import PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonMilnorCup

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Algebraic Beilinson–Kato Zeta Elements in Modular Milnor $K_2$

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module builds the
genuine algebraic Beilinson–Kato zeta elements
$$z_{L, c, d}(a, b) = \{{}_c g_{L, a}, {}_d g_{L, b}\} \in K_2^{\mathrm{M}}(Y_1(L)_R)$$
inside the live Milnor $K_2$ group `MilnorKTheory.MilnorKGroup (Y1CoordRing R L) 2`, reusing
`AlgebraicSiegelUnits`, `MilnorKTheory`, and `BeilinsonMilnorCup` with zero duplication, following
K. Kato (*Astérisque* **295**, 2004, §§2–4) and A. A. Beilinson (*J. Soviet Math.* **30**, 1985):

1. **Universal Algebraic Zeta Elements and Smoothing Compatibility**
   (`beilinsonKatoZeta`, `beilinsonKatoZeta_def`, `beilinsonKatoZeta_neg_left`,
   `beilinsonKatoZeta_neg_right`, `beilinsonKatoZeta_add_mul_left`,
   `beilinsonKatoZeta_add_mul_right`, `beilinsonKatoZeta_map`,
   `beilinsonKatoZeta_smoothing_left`, `beilinsonKatoZeta_smoothing_right`):
   constructs $z_{L, c, d}(a, b) \in K_2^{\mathrm{M}}(\mathrm{Y1CoordRing}\, R\, L)$, establishes
   evenness, mod-$L$ periodicity, base-change functoriality, and Kato's exact $(c_1, c_2)$ and
   $(d_1, d_2)$ smoothing compatibility laws in algebraic $K_2$.
2. **Modular Tower Pullback, Diamond Equivariance, and Norm Projection Formula**
   (`beilinsonKatoZeta_degeneracy_pullback`, `beilinsonKatoZeta_diamond_pullback`,
   `sum_map_symbol₂_of_invariant_left`, `sum_map_symbol₂_of_invariant_right`,
   `diamondKernelFinset`, `y1SiegelUnit_diamond_invariant_of_mod_eq_one`,
   `beilinsonKatoZeta_diamondKernel_trace_left`):
   proves exact algebraic degeneracy pullback along $Y_1(N) \to Y_1(M)$ ($M \mid N$), diamond
   equivariance under $\langle u \rangle^*$ ($u \in (\mathbb{Z}/L\mathbb{Z})^\times$), and the
   genuine algebraic norm/trace projection formula over the diamond kernel
   $H_{N/M} = \ker((\mathbb{Z}/N\mathbb{Z})^\times \to (\mathbb{Z}/M\mathbb{Z})^\times)$ in
   $K_2^{\mathrm{M}}(\mathrm{Y1CoordRing}\, R\, N)$.
3. **Function-Field Pushforward, Real/$p$-Adic Tame Regulators, and Non-Triviality**
   (`beilinsonKatoZetaField`, `beilinsonKatoZetaField_skew`,
   `beilinsonKatoZetaField_diag_two_torsion`, `beilinsonKatoZetaField_diag_eq_neg_one`,
   `realHilbertSymbolHom`, `padicTameHom`, `padicTameHom_ofAdd_symbol₂_eq_tameSteinbergSymbol`,
   `beilinsonKatoZeta_levelFour_realHilbert_nontrivial`,
   `beilinsonKatoZeta_levelFour_tame31_nonTwoTorsion`):
   pushes zeta elements forward to $K_2^{\mathrm{M}}(K(Y_1(L)))$, proves skew-symmetry and
   diagonal $2$-torsion, links the $p$-adic Bass–Tate tame residue homomorphism `padicTameHom` to
   `BeilinsonMilnorCup.tameSteinbergSymbol`, and certifies both real-Hilbert non-triviality at
   $(1, 1) \in Y_1(4)(\mathbb{Q})$ and **non-$2$-torsion off-diagonal non-triviality**
   (`2 • z_{4, 5, 5}(1, 2) ≠ 0`, detected by the $31$-adic tame residue `2 ∈ (ZMod 31)ˣ`) at
   $(1, 2) \in Y_1(4)(\mathbb{Q})$.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MilnorKTheory Polynomial WeierstrassCurve
open TauCeti.AlgebraicGeometry
open PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonMilnorCup
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

namespace PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

universe u

/-! ### 1. Universal Algebraic Beilinson–Kato Zeta Elements in $K_2^{\mathrm{M}}(Y_1(L)_R)$ -/

section UniversalZetaElements

/-- **Universal Algebraic Beilinson–Kato Zeta Element** (*Astérisque* **295**, §§2–4):
for `4 ≤ L`, `IsUnit (L : R)`, smoothing parameters `c, d` coprime to `6 L`, and torsion indices
`a, b : ℤ` not divisible by `L`, defined in `MilnorKGroup (Y1CoordRing R L) 2` as the Milnor
Steinberg symbol `symbol₂ ({}_c g_{L, a}) ({}_d g_{L, b})`. -/
@[expose] def beilinsonKatoZeta (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) (c d : ℕ) (hc : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    MilnorKGroup (Y1CoordRing R L) 2 :=
  symbol₂ (y1SiegelUnit R L h4 hLR c hc a ha) (y1SiegelUnit R L h4 hLR d hd b hb)

/-- Unfolding formula for `beilinsonKatoZeta`. -/
theorem beilinsonKatoZeta_def (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) (c d : ℕ) (hc : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    beilinsonKatoZeta R L h4 hLR c d hc hd a b ha hb =
      symbol₂ (y1SiegelUnit R L h4 hLR c hc a ha) (y1SiegelUnit R L h4 hLR d hd b hb) :=
  rfl

/-- Left evenness of `beilinsonKatoZeta`: `z_{L, c, d}(-a, b) = z_{L, c, d}(a, b)`. -/
theorem beilinsonKatoZeta_neg_left (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) (c d : ℕ) (hc : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    beilinsonKatoZeta R L h4 hLR c d hc hd (-a) b (fun hd ↦ ha (dvd_neg.mp hd)) hb =
      beilinsonKatoZeta R L h4 hLR c d hc hd a b ha hb := by
  rw [beilinsonKatoZeta_def, beilinsonKatoZeta_def, y1SiegelUnit_neg]

/-- Right evenness of `beilinsonKatoZeta`: `z_{L, c, d}(a, -b) = z_{L, c, d}(a, b)`. -/
theorem beilinsonKatoZeta_neg_right (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) (c d : ℕ) (hc : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    beilinsonKatoZeta R L h4 hLR c d hc hd a (-b) ha (fun hd ↦ hb (dvd_neg.mp hd)) =
      beilinsonKatoZeta R L h4 hLR c d hc hd a b ha hb := by
  rw [beilinsonKatoZeta_def, beilinsonKatoZeta_def, y1SiegelUnit_neg]

/-- Left mod-`L` periodicity of `beilinsonKatoZeta`:
`z_{L, c, d}(a + k L, b) = z_{L, c, d}(a, b)`. -/
theorem beilinsonKatoZeta_add_mul_left (R : Type) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) (c d : ℕ) (hc : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b k : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    beilinsonKatoZeta R L h4 hLR c d hc hd (a + k * (L : ℤ)) b
        (fun h ↦ ha ((dvd_add_left (dvd_mul_left (L : ℤ) k)).mp h)) hb =
      beilinsonKatoZeta R L h4 hLR c d hc hd a b ha hb := by
  rw [beilinsonKatoZeta_def, beilinsonKatoZeta_def, y1SiegelUnit_add_mul]

/-- Right mod-`L` periodicity of `beilinsonKatoZeta`:
`z_{L, c, d}(a, b + k L) = z_{L, c, d}(a, b)`. -/
theorem beilinsonKatoZeta_add_mul_right (R : Type) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) (c d : ℕ) (hc : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b k : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    beilinsonKatoZeta R L h4 hLR c d hc hd a (b + k * (L : ℤ)) ha
        (fun h ↦ hb ((dvd_add_left (dvd_mul_left (L : ℤ) k)).mp h)) =
      beilinsonKatoZeta R L h4 hLR c d hc hd a b ha hb := by
  rw [beilinsonKatoZeta_def, beilinsonKatoZeta_def, y1SiegelUnit_add_mul]

/-- **Base-Change Functoriality of `beilinsonKatoZeta`** along any ring homomorphism
`φ : R →+* S`. -/
theorem beilinsonKatoZeta_map {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    (c d : ℕ) (hc : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    MilnorKGroup.map 2 (y1CoordRingMap φ L h4)
        (beilinsonKatoZeta R L h4 hLR c d hc hd a b ha hb) =
      beilinsonKatoZeta S L h4 (by simpa only [map_natCast] using hLR.map φ) c d hc hd a b ha hb :=
  by
  rw [beilinsonKatoZeta_def, beilinsonKatoZeta_def, MilnorKGroup.map_symbol₂, y1SiegelUnit_map,
    y1SiegelUnit_map]

/-- **Exact Left $(c_1, c_2)$-Smoothing Compatibility in $K_2^{\mathrm{M}}(Y_1(L)_R)$**
(*Astérisque* **295**, Prop. 2.4):
`c₂² • z_{L, c₁, d}(a, b) - z_{L, c₁, d}(c₂ a, b) =
 c₁² • z_{L, c₂, d}(a, b) - z_{L, c₂, d}(c₁ a, b)`. -/
theorem beilinsonKatoZeta_smoothing_left (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) {c₁ c₂ d : ℕ}
    (hc₁ : Nat.Coprime c₁ (6 * L)) (hc₂ : Nat.Coprime c₂ (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    c₂ ^ 2 • beilinsonKatoZeta R L h4 hLR c₁ d hc₁ hd a b ha hb -
        beilinsonKatoZeta R L h4 hLR c₁ d hc₁ hd ((c₂ : ℤ) * a) b
          (not_dvd_mul_of_coprime hc₂ ha) hb =
      c₁ ^ 2 • beilinsonKatoZeta R L h4 hLR c₂ d hc₂ hd a b ha hb -
        beilinsonKatoZeta R L h4 hLR c₂ d hc₂ hd ((c₁ : ℤ) * a) b
          (not_dvd_mul_of_coprime hc₁ ha) hb := by
  have hsm := y1SiegelUnit_smoothing_compat R L h4 hLR hc₁ hc₂ a ha
  have hsym := congrArg (fun u ↦ symbol₂ u (y1SiegelUnit R L h4 hLR d hd b hb)) hsm
  simpa only [beilinsonKatoZeta_def, symbol₂_mul_left, symbol₂_pow_left, symbol₂_inv_left,
    sub_eq_add_neg] using hsym

/-- **Exact Right $(d_1, d_2)$-Smoothing Compatibility in $K_2^{\mathrm{M}}(Y_1(L)_R)$**:
`d₂² • z_{L, c, d₁}(a, b) - z_{L, c, d₁}(a, d₂ b) =
 d₁² • z_{L, c, d₂}(a, b) - z_{L, c, d₂}(a, d₁ b)`. -/
theorem beilinsonKatoZeta_smoothing_right (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) {c d₁ d₂ : ℕ}
    (hc : Nat.Coprime c (6 * L)) (hd₁ : Nat.Coprime d₁ (6 * L)) (hd₂ : Nat.Coprime d₂ (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    d₂ ^ 2 • beilinsonKatoZeta R L h4 hLR c d₁ hc hd₁ a b ha hb -
        beilinsonKatoZeta R L h4 hLR c d₁ hc hd₁ a ((d₂ : ℤ) * b)
          ha (not_dvd_mul_of_coprime hd₂ hb) =
      d₁ ^ 2 • beilinsonKatoZeta R L h4 hLR c d₂ hc hd₂ a b ha hb -
        beilinsonKatoZeta R L h4 hLR c d₂ hc hd₂ a ((d₁ : ℤ) * b)
          ha (not_dvd_mul_of_coprime hd₁ hb) := by
  have hsm := y1SiegelUnit_smoothing_compat R L h4 hLR hd₁ hd₂ b hb
  have hsym := congrArg (fun v ↦ symbol₂ (y1SiegelUnit R L h4 hLR c hc a ha) v) hsm
  have hpow_r : ∀ (u v : (Y1CoordRing R L)ˣ) (n : ℕ), symbol₂ u (v ^ n) = n • symbol₂ u v := by
    intro u v n
    simpa only [zpow_natCast, natCast_zsmul] using symbol₂_zpow_right u v (n : ℤ)
  simpa only [beilinsonKatoZeta_def, symbol₂_mul_right, hpow_r, symbol₂_inv_right,
    sub_eq_add_neg] using hsym

end UniversalZetaElements

/-! ### 2. Modular Tower Pullback, Diamond Equivariance, and Norm Projection Formula -/

section TowerAndNormProjection

/-- **Exact Algebraic Degeneracy Pullback in $K_2^{\mathrm{M}}$** along $Y_1(N) \to Y_1(M)$
(`M ∣ N`, `4 ≤ M`):
`π_*({}_c g_{M, a}, {}_d g_{M, b}) = {{}_c g_{N, (N/M) a}, {}_d g_{N, (N/M) b}}`. -/
theorem beilinsonKatoZeta_degeneracy_pullback (R : Type) [CommRing R] {M N : ℕ} [NeZero M]
    [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N) (hNR : IsUnit (N : R))
    (c d : ℕ) (hcN : Nat.Coprime c (6 * N)) (hdN : Nat.Coprime d (6 * N))
    (a b : ℤ) (ha : ¬((M : ℤ) ∣ a)) (hb : ¬((M : ℤ) ∣ b)) :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    have hMR : IsUnit (M : R) := isUnit_of_mul_isUnit_left (y := ((N / M : ℕ) : R)) (by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hMN]; exact hNR)
    have hcM : Nat.Coprime c (6 * M) := hcN.coprime_dvd_right (mul_dvd_mul_left 6 hMN)
    have hdM : Nat.Coprime d (6 * M) := hdN.coprime_dvd_right (mul_dvd_mul_left 6 hMN)
    have haN : ¬((N : ℤ) ∣ ((N / M : ℕ) : ℤ) * a) := by
      intro ⟨q, hq⟩
      have hM_mul : ((N / M : ℕ) : ℤ) * (M : ℤ) = (N : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hMN
      have hpos : ((N / M : ℕ) : ℤ) ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
          (Nat.pos_of_ne_zero (NeZero.ne M))
        omega
      refine ha ⟨q, mul_left_cancel₀ hpos ?_⟩
      calc ((N / M : ℕ) : ℤ) * a = (N : ℤ) * q := hq
        _ = ((N / M : ℕ) : ℤ) * ((M : ℤ) * q) := by rw [← hM_mul]; ring
    have hbN : ¬((N : ℤ) ∣ ((N / M : ℕ) : ℤ) * b) := by
      intro ⟨q, hq⟩
      have hM_mul : ((N / M : ℕ) : ℤ) * (M : ℤ) = (N : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hMN
      have hpos : ((N / M : ℕ) : ℤ) ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
          (Nat.pos_of_ne_zero (NeZero.ne M))
        omega
      refine hb ⟨q, mul_left_cancel₀ hpos ?_⟩
      calc ((N / M : ℕ) : ℤ) * b = (N : ℤ) * q := hq
        _ = ((N / M : ℕ) : ℤ) * ((M : ℤ) * q) := by rw [← hM_mul]; ring
    MilnorKGroup.map 2 (y1CoordRingDegeneracyHom R h4M hMN).toRingHom
        (beilinsonKatoZeta R M h4M hMR c d hcM hdM a b ha hb) =
      beilinsonKatoZeta R N h4N hNR c d hcN hdN
        (((N / M : ℕ) : ℤ) * a) (((N / M : ℕ) : ℤ) * b) haN hbN := by
  intro h4N hMR hcM hdM haN hbN
  rw [beilinsonKatoZeta_def, beilinsonKatoZeta_def, MilnorKGroup.map_symbol₂,
    y1SiegelUnit_degeneracy_pullback R h4M hMN hNR c hcN a ha,
    y1SiegelUnit_degeneracy_pullback R h4M hMN hNR d hdN b hb]

/-- **Exact Algebraic Diamond Equivariance in $K_2^{\mathrm{M}}(Y_1(L)_R)$** under
`⟨u⟩^*` (`u ∈ (ZMod L)ˣ`). -/
theorem beilinsonKatoZeta_diamond_pullback (R : Type) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) (u : (ZMod L)ˣ)
    (c d : ℕ) (hc : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    have hau : ¬((L : ℤ) ∣ (u.val.val : ℤ) * a) := by
      have hu_unit : IsUnit ((u.val.val : ℕ) : ZMod L) := by simp
      have hcop : IsCoprime (L : ℤ) (u.val.val : ℤ) :=
        (Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime u.val.val L).mp hu_unit)).symm
      intro h; exact ha (hcop.dvd_of_dvd_mul_left h)
    have hbu : ¬((L : ℤ) ∣ (u.val.val : ℤ) * b) := by
      have hu_unit : IsUnit ((u.val.val : ℕ) : ZMod L) := by simp
      have hcop : IsCoprime (L : ℤ) (u.val.val : ℤ) :=
        (Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime u.val.val L).mp hu_unit)).symm
      intro h; exact hb (hcop.dvd_of_dvd_mul_left h)
    MilnorKGroup.map 2 (y1CoordRingDiamondAut R L h4 u).toRingHom
        (beilinsonKatoZeta R L h4 hLR c d hc hd a b ha hb) =
      beilinsonKatoZeta R L h4 hLR c d hc hd
        ((u.val.val : ℤ) * a) ((u.val.val : ℤ) * b) hau hbu := by
  intro hau hbu
  rw [beilinsonKatoZeta_def, beilinsonKatoZeta_def, MilnorKGroup.map_symbol₂,
    y1SiegelUnit_diamond_pullback R L h4 hLR u c hc a ha,
    y1SiegelUnit_diamond_pullback R L h4 hLR u d hd b hb]

/-- **General Left-Invariant Norm Projection Formula in $K_2^{\mathrm{M}}(A)$**: for any finite
family of ring endomorphisms `σ_i : A →+* A` fixing a unit `u ∈ Aˣ`, summing `σ_{i, *}{u, v}`
equals `{u, ∏_i σ_i(v)}`. -/
theorem sum_map_symbol₂_of_invariant_left {A : Type*} [CommRing A] {ι : Type*}
    (s : Finset ι) (σ : ι → A →+* A) (u v : Aˣ)
    (hu : ∀ i ∈ s, Units.map (σ i : A →* A) u = u) :
    ∑ i ∈ s, MilnorKGroup.map 2 (σ i) (symbol₂ u v) =
      symbol₂ u (∏ i ∈ s, Units.map (σ i : A →* A) v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, symbol₂_mul_right, MilnorKGroup.map_symbol₂,
      hu j (Finset.mem_insert_self j t),
      ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))]

/-- **General Right-Invariant Norm Projection Formula in $K_2^{\mathrm{M}}(A)$**: for any finite
family of ring endomorphisms `σ_i : A →+* A` fixing a unit `v ∈ Aˣ`, summing `σ_{i, *}{u, v}`
equals `{∏_i σ_i(u), v}`. -/
theorem sum_map_symbol₂_of_invariant_right {A : Type*} [CommRing A] {ι : Type*}
    (s : Finset ι) (σ : ι → A →+* A) (u v : Aˣ)
    (hv : ∀ i ∈ s, Units.map (σ i : A →* A) v = v) :
    ∑ i ∈ s, MilnorKGroup.map 2 (σ i) (symbol₂ u v) =
      symbol₂ (∏ i ∈ s, Units.map (σ i : A →* A) u) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, symbol₂_mul_left, MilnorKGroup.map_symbol₂,
      hv j (Finset.mem_insert_self j t),
      ih (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))]

/-- Finite set of diamond units `u ∈ (ZMod N)ˣ` congruent to `1 (mod M)`, i.e. the kernel of
`(ZMod N)ˣ → (ZMod M)ˣ`. -/
@[expose] def diamondKernelFinset (M N : ℕ) [NeZero N] : Finset (ZMod N)ˣ :=
  Finset.univ.filter fun u : (ZMod N)ˣ ↦ (u.val.val : ZMod M) = 1

/-- Membership characterization for `diamondKernelFinset M N`. -/
@[simp]
theorem mem_diamondKernelFinset {M N : ℕ} [NeZero N] {u : (ZMod N)ˣ} :
    u ∈ diamondKernelFinset M N ↔ (u.val.val : ZMod M) = 1 := by
  simp [diamondKernelFinset]

/-- **Diamond-Kernel Invariance of Pulled-Back Siegel Units**: if `M ∣ N` and `u ≡ 1 (mod M)`, then
the diamond automorphism `⟨u⟩^*` fixes `${}_c g_{N, (N/M) a} = \pi^*({}_c g_{M, a})`. -/
theorem y1SiegelUnit_diamond_invariant_of_mod_eq_one (R : Type) [CommRing R] {M N : ℕ}
    [NeZero N] (h4N : 4 ≤ N) (hMN : M ∣ N) (hNR : IsUnit (N : R))
    (u : (ZMod N)ˣ) (hu : (u.val.val : ZMod M) = 1)
    (c : ℕ) (hc : Nat.Coprime c (6 * N)) (a : ℤ)
    (haN : ¬((N : ℤ) ∣ ((N / M : ℕ) : ℤ) * a)) :
    Units.map ((y1CoordRingDiamondAut R N h4N u).toRingHom :
        Y1CoordRing R N →* Y1CoordRing R N)
        (y1SiegelUnit R N h4N hNR c hc (((N / M : ℕ) : ℤ) * a) haN) =
      y1SiegelUnit R N h4N hNR c hc (((N / M : ℕ) : ℤ) * a) haN := by
  rw [y1SiegelUnit_diamond_pullback R N h4N hNR u c hc (((N / M : ℕ) : ℤ) * a) haN]
  have hdvdM : (M : ℤ) ∣ ((u.val.val : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hu, sub_self]
  obtain ⟨k, hk⟩ := hdvdM
  have hM_mul : ((N / M : ℕ) : ℤ) * (M : ℤ) = (N : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hMN
  have hdiff : (u.val.val : ℤ) * (((N / M : ℕ) : ℤ) * a) =
      ((N / M : ℕ) : ℤ) * a + (k * a) * (N : ℤ) := by
    calc (u.val.val : ℤ) * (((N / M : ℕ) : ℤ) * a)
        = ((N / M : ℕ) : ℤ) * a + ((u.val.val : ℤ) - 1) * (((N / M : ℕ) : ℤ) * a) := by ring
      _ = ((N / M : ℕ) : ℤ) * a + ((M : ℤ) * k) * (((N / M : ℕ) : ℤ) * a) := by rw [hk]
      _ = ((N / M : ℕ) : ℤ) * a + (k * a) * (((N / M : ℕ) : ℤ) * (M : ℤ)) := by ring
      _ = ((N / M : ℕ) : ℤ) * a + (k * a) * (N : ℤ) := by rw [hM_mul]
  have hper := y1SiegelUnit_add_mul R N h4N hNR c hc (((N / M : ℕ) : ℤ) * a) (k * a) haN
  have hcongr : ∀ {x₁ x₂ : ℤ} (_ : x₁ = x₂) (h₁ : ¬((N : ℤ) ∣ x₁)) (h₂ : ¬((N : ℤ) ∣ x₂)),
      y1SiegelUnit R N h4N hNR c hc x₁ h₁ = y1SiegelUnit R N h4N hNR c hc x₂ h₂ := by
    intro x₁ x₂ h h₁ h₂; subst h; rfl
  exact (hcongr hdiff _ _).trans hper

/-- **Algebraic Modular-Tower Norm Projection Formula in $K_2^{\mathrm{M}}(Y_1(N)_R)$**:
for `M ∣ N`, summing `⟨u⟩_* {π^*({}_c g_{M, a}), {}_d g_{N, b}}` over the diamond kernel
`u ∈ ker((ZMod N)ˣ → (ZMod M)ˣ)` contracts into the single symbol
`{π^*({}_c g_{M, a}), ∏_{u ∈ H_{N/M}} ⟨u⟩^*({}_d g_{N, b})}`. -/
theorem beilinsonKatoZeta_diamondKernel_trace_left (R : Type) [CommRing R] {M N : ℕ}
    [NeZero N] (h4N : 4 ≤ N) (hMN : M ∣ N) (hNR : IsUnit (N : R))
    (c d : ℕ) (hc : Nat.Coprime c (6 * N)) (hd : Nat.Coprime d (6 * N))
    (a b : ℤ) (haN : ¬((N : ℤ) ∣ ((N / M : ℕ) : ℤ) * a)) (hb : ¬((N : ℤ) ∣ b)) :
    ∑ u ∈ diamondKernelFinset M N,
        MilnorKGroup.map 2 (y1CoordRingDiamondAut R N h4N u).toRingHom
          (beilinsonKatoZeta R N h4N hNR c d hc hd (((N / M : ℕ) : ℤ) * a) b haN hb) =
      symbol₂ (y1SiegelUnit R N h4N hNR c hc (((N / M : ℕ) : ℤ) * a) haN)
        (∏ u ∈ diamondKernelFinset M N,
          Units.map ((y1CoordRingDiamondAut R N h4N u).toRingHom :
            Y1CoordRing R N →* Y1CoordRing R N)
            (y1SiegelUnit R N h4N hNR d hd b hb)) :=
  sum_map_symbol₂_of_invariant_left (diamondKernelFinset M N)
    (fun u ↦ (y1CoordRingDiamondAut R N h4N u).toRingHom)
    (y1SiegelUnit R N h4N hNR c hc (((N / M : ℕ) : ℤ) * a) haN)
    (y1SiegelUnit R N h4N hNR d hd b hb)
    fun u hu ↦ y1SiegelUnit_diamond_invariant_of_mod_eq_one R h4N hMN hNR u
      (mem_diamondKernelFinset.mp hu) c hc a haN

end TowerAndNormProjection

/-! ### 3. Function-Field Pushforward, Real/$p$-Adic Regulators, and Non-Triviality -/

section FunctionFieldAndRegulators

/-- Any nonzero natural number is invertible in a field admitting a ring homomorphism into `ℂ`. -/
theorem isUnit_natCast_of_ringHom_complex {K : Type} [Field K] (φ : K →+* ℂ)
    (L : ℕ) [NeZero L] : IsUnit (L : K) :=
  isUnit_iff_ne_zero.mpr fun h0 ↦
    (Nat.cast_ne_zero.mpr (NeZero.ne L) : (L : ℂ) ≠ 0)
      (by simpa only [map_natCast, map_zero] using congrArg φ h0)

/-- **Function-Field Beilinson–Kato Zeta Element** in `MilnorKGroup (Y1FunctionField K L) 2`,
for any field `K` embedding into `ℂ` (in particular `ℚ`, `ℚ(ζ_L)`, `ℂ`). -/
@[expose] def beilinsonKatoZetaField {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (c d : ℕ) (hc : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    MilnorKGroup (Y1FunctionField K L) 2 :=
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  MilnorKGroup.map 2 (algebraMap (Y1CoordRing K L) (Y1FunctionField K L))
    (beilinsonKatoZeta K L h4 (isUnit_natCast_of_ringHom_complex φ L) c d hc hd a b ha hb)

/-- Definitional unfolding of `beilinsonKatoZetaField`. -/
theorem beilinsonKatoZetaField_def {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (c d : ℕ) (hc : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    beilinsonKatoZetaField φ L h4 c d hc hd a b ha hb =
      MilnorKGroup.map 2 (algebraMap (Y1CoordRing K L) (Y1FunctionField K L))
        (beilinsonKatoZeta K L h4 (isUnit_natCast_of_ringHom_complex φ L) c d hc hd a b ha hb) :=
  rfl

/-- **Exact Skew-Symmetry in $K_2^{\mathrm{M}}(K(Y_1(L)))$**:
`z_{L, c, d}(a, b) = -z_{L, d, c}(b, a)`. -/
theorem beilinsonKatoZetaField_skew {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (c d : ℕ) (hc : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    beilinsonKatoZetaField φ L h4 c d hc hd a b ha hb =
      -beilinsonKatoZetaField φ L h4 d c hd hc b a hb ha := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  simp only [beilinsonKatoZetaField, beilinsonKatoZeta_def, MilnorKGroup.map_symbol₂]
  exact symbol₂_symm _ _

/-- **Diagonal $2$-Torsion in $K_2^{\mathrm{M}}(K(Y_1(L)))$**:
`2 • z_{L, c, c}(a, a) = 0`. -/
theorem beilinsonKatoZetaField_diag_two_torsion {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4 : 4 ≤ L) (c : ℕ) (hc : Nat.Coprime c (6 * L))
    (a : ℤ) (ha : ¬((L : ℤ) ∣ a)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    2 • beilinsonKatoZetaField φ L h4 c c hc hc a a ha ha = 0 := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  simp only [beilinsonKatoZetaField, beilinsonKatoZeta_def, MilnorKGroup.map_symbol₂]
  exact two_nsmul_symbol₂_self _

/-- **Diagonal Steinberg Reduction in $K_2^{\mathrm{M}}(K(Y_1(L)))$**:
`z_{L, c, c}(a, a) = {{}_c g_{L, a}, -1}`. -/
theorem beilinsonKatoZetaField_diag_eq_neg_one {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4 : 4 ≤ L) (c : ℕ) (hc : Nat.Coprime c (6 * L))
    (a : ℤ) (ha : ¬((L : ℤ) ∣ a)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    beilinsonKatoZetaField φ L h4 c c hc hc a a ha ha =
      symbol₂ (Units.map (algebraMap (Y1CoordRing K L) (Y1FunctionField K L) :
        Y1CoordRing K L →* Y1FunctionField K L)
        (y1SiegelUnit K L h4 (isUnit_natCast_of_ringHom_complex φ L) c hc a ha)) (-1) := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  simp only [beilinsonKatoZetaField, beilinsonKatoZeta_def, MilnorKGroup.map_symbol₂]
  exact symbol₂_self_eq_neg_one _

/-- The real archimedean Hilbert symbol pulled back to `ℚˣ` is a Steinberg symbol. -/
theorem isSteinbergSymbol_realHilbert_rat :
    TauCeti.IsSteinbergSymbol
      (fun u v : ℚˣ ↦ TauCeti.hilbertSymbol
        (Units.map (Rat.castHom ℝ : ℚ →* ℝ) u)
        (Units.map (Rat.castHom ℝ : ℚ →* ℝ) v)) := by
  rw [TauCeti.isSteinbergSymbol_iff]
  have hs := TauCeti.isSteinbergSymbol_iff.mp TauCeti.isSteinbergSymbol_hilbertSymbol_real
  refine ⟨fun a₁ a₂ b ↦ by rw [map_mul, hs.1], fun a b₁ b₂ ↦ by rw [map_mul, hs.2.1],
    fun a h ↦ ?_⟩
  have hR : (1 : ℝ) - (Units.map (Rat.castHom ℝ : ℚ →* ℝ) a : ℝˣ) ≠ 0 := by
    change (1 : ℝ) - ((a : ℚ) : ℝ) ≠ 0
    exact_mod_cast h
  have hunit : Units.map (Rat.castHom ℝ : ℚ →* ℝ) (Units.mk0 ((1 : ℚ) - a) h) =
      Units.mk0 ((1 : ℝ) - (Units.map (Rat.castHom ℝ : ℚ →* ℝ) a : ℝˣ)) hR := by
    ext; simp
  rw [hunit]
  exact hs.2.2 _ hR

/-- **Real Hilbert Symbol Homomorphism** `Multiplicative (K_2^M(ℚ)) →* ℤˣ`, descending the
archimedean Steinberg symbol `(·, ·)_ℝ`. -/
@[expose] def realHilbertSymbolHom : Multiplicative (MilnorKGroup ℚ 2) →* ℤˣ :=
  (steinbergSymbolEquiv ℚ ℤˣ).symm ⟨_, isSteinbergSymbol_realHilbert_rat⟩

/-- Evaluation of `realHilbertSymbolHom` on a rational symbol `{u, v}`. -/
@[simp]
theorem realHilbertSymbolHom_ofAdd_symbol₂ (u v : ℚˣ) :
    realHilbertSymbolHom (Multiplicative.ofAdd (symbol₂ u v)) =
      TauCeti.hilbertSymbol
        (Units.map (Rat.castHom ℝ : ℚ →* ℝ) u)
        (Units.map (Rat.castHom ℝ : ℚ →* ℝ) v) :=
  steinbergSymbolEquiv_symm_apply_symbol₂ ℚ ℤˣ ⟨_, isSteinbergSymbol_realHilbert_rat⟩ u v

/-- **Canonical $p$-Adic Bass–Tate Tame Residue Homomorphism**
`∂_p : Multiplicative (K_2^M(ℚ)) →* (ZMod p)ˣ` for any prime `p`, obtained by composing
`MilnorKGroup.map 2 (algebraMap ℚ ℚ_[p])`, `MilnorKTheory.tameHom ℤ_[p] ℚ_[p]`, and
`PadicInt.residueField : IsLocalRing.ResidueField ℤ_[p] ≃+* ZMod p`. -/
@[expose] def padicTameHom (p : ℕ) [Fact p.Prime] :
    Multiplicative (MilnorKGroup ℚ 2) →* (ZMod p)ˣ :=
  (Units.map (PadicInt.residueField (p := p) :
      IsLocalRing.ResidueField ℤ_[p] →* ZMod p)).comp
    ((tameHom ℤ_[p] ℚ_[p]).comp
      (AddMonoidHom.toMultiplicative (MilnorKGroup.map 2 (algebraMap ℚ ℚ_[p]))))

/-- **Bridge Between Algebraic `padicTameHom` and `BeilinsonMilnorCup.tameSteinbergSymbol`**:
if `u = p^m · u₀` and `v = p^n · v₀` in `ℚ_[p]ˣ` with `u₀, v₀ ∈ ℤ_[p]ˣ`, then
`padicTameHom p {u, v}` equals `tameSteinbergSymbol m n (bar u₀) (bar v₀)` in `(ZMod p)ˣ`. -/
theorem padicTameHom_ofAdd_symbol₂_eq_tameSteinbergSymbol (p : ℕ) [hp : Fact p.Prime]
    (u v : ℚˣ) (m n : ℤ) (u₀ v₀ : ℤ_[p]ˣ)
    (hu : Units.map (algebraMap ℚ ℚ_[p] : ℚ →* ℚ_[p]) u =
      Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p]) u₀ *
        (Units.mk0 (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]))
          (by simpa using (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℚ_[p]) ≠ 0))) ^ m)
    (hv : Units.map (algebraMap ℚ ℚ_[p] : ℚ →* ℚ_[p]) v =
      Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p]) v₀ *
        (Units.mk0 (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]))
          (by simpa using (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℚ_[p]) ≠ 0))) ^ n) :
    padicTameHom p (Multiplicative.ofAdd (symbol₂ u v)) =
      tameSteinbergSymbol m n
        (Units.map (PadicInt.toZMod (p := p)).toMonoidHom u₀)
        (Units.map (PadicInt.toZMod (p := p)).toMonoidHom v₀) := by
  have hp_ne : algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]) ≠ 0 := by
    simpa using (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℚ_[p]) ≠ 0)
  let _π : ℚ_[p]ˣ := Units.mk0 (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p])) hp_ne
  have hirr : Irreducible (p : ℤ_[p]) := PadicInt.irreducible_p
  have hres : ∀ w : ℤ_[p]ˣ,
      Units.map (PadicInt.residueField (p := p) : IsLocalRing.ResidueField ℤ_[p] →* ZMod p)
        (Units.map (IsLocalRing.residue ℤ_[p] : ℤ_[p] →* IsLocalRing.ResidueField ℤ_[p]) w) =
        Units.map (PadicInt.toZMod (p := p)).toMonoidHom w := by
    intro w
    ext
    simp only [Units.coe_map, MonoidHom.coe_ofClass]
    change PadicInt.residueField (IsLocalRing.residue ℤ_[p] (w : ℤ_[p])) =
      PadicInt.toZMod (w : ℤ_[p])
    rfl
  have hneg : Units.map (PadicInt.residueField (p := p) :
      IsLocalRing.ResidueField ℤ_[p] →* ZMod p) (-1) = -1 := by
    ext
    simp
  change Units.map (PadicInt.residueField (p := p) : IsLocalRing.ResidueField ℤ_[p] →* ZMod p)
      (tameHom ℤ_[p] ℚ_[p] (Multiplicative.ofAdd
        (MilnorKGroup.map 2 (algebraMap ℚ ℚ_[p]) (symbol₂ u v)))) = _
  rw [MilnorKGroup.map_symbol₂, tameHom_ofAdd_symbol₂, hu, hv]
  have hs := TauCeti.isSteinbergSymbol_tameSymbol ℤ_[p] ℚ_[p]
  rw [hs.map_mul_left, hs.map_mul_right, hs.map_mul_right,
    TauCeti.tameSymbol_units_map, one_mul, hs.map_zpow_right, hs.map_zpow_left,
    hs.map_zpow_left, hs.map_zpow_right,
    TauCeti.tameSymbol_unit_irreducible ℤ_[p] ℚ_[p] u₀ hirr hp_ne,
    TauCeti.tameSymbol_irreducible_unit ℤ_[p] ℚ_[p] hirr hp_ne v₀,
    TauCeti.tameSymbol_irreducible_self ℤ_[p] ℚ_[p] hirr hp_ne]
  change _ = (-1 : (ZMod p)ˣ) ^ (m * n) *
    (Units.map (PadicInt.toZMod (p := p)).toMonoidHom u₀) ^ n *
    (Units.map (PadicInt.toZMod (p := p)).toMonoidHom v₀) ^ (-m)
  simp only [map_mul, map_zpow, map_inv, hres, hneg]
  rw [inv_zpow', ← zpow_mul, mul_comm n m]
  ac_rfl

private theorem evalEval_ψ_tateNormalForm_one_exact {b : ℚ} (hb : b ≠ 0) :
    let W := WeierstrassCurve.tateNormalForm (1 : ℚ) b
    W.Δ = b ^ 4 * (1 - 16 * b) ∧
    W.ψ₂.evalEval 0 0 = b ∧
    W.Ψ₃.eval 0 = b ^ 3 ∧
    W.preΨ₄.eval 0 = 0 ∧
    (W.ψ 4).evalEval 0 0 = 0 ∧
    (W.ψ 5).evalEval 0 0 = -b ^ 9 ∧
    (W.ψ 10).evalEval 0 0 = b ^ 37 := by
  intro W
  have hΔ : W.Δ = b ^ 4 * (1 - 16 * b) := by
    simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, WeierstrassCurve.tateNormalForm_a₁, WeierstrassCurve.tateNormalForm_a₂,
      WeierstrassCurve.tateNormalForm_a₃, WeierstrassCurve.tateNormalForm_a₄,
      WeierstrassCurve.tateNormalForm_a₆]
    ring
  have hψ2 : W.ψ₂.evalEval 0 0 = b := by
    simp [W, WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY]
  have hΨ3 : W.Ψ₃.eval 0 = b ^ 3 := by
    simp [W, WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  have hpre4 : W.preΨ₄.eval 0 = 0 := by
    simp [W, WeierstrassCurve.preΨ₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hψ_eds : ∀ k : ℤ, (W.ψ k).evalEval 0 0 = normEDS b (b ^ 3) 0 k := fun k ↦ by
    change Polynomial.evalEvalRingHom (0 : ℚ) 0 (W.ψ k) = _
    rw [WeierstrassCurve.ψ, map_normEDS]
    change normEDS (W.ψ₂.evalEval 0 0) ((Polynomial.C W.Ψ₃).evalEval 0 0)
      ((Polynomial.C W.preΨ₄).evalEval 0 0) k = _
    simp only [Polynomial.evalEval_C, hψ2, hΨ3, hpre4]
  have h4 : normEDS b (b ^ 3) 0 4 = 0 := by
    rw [normEDS_four, zero_mul]
  have h5 : normEDS b (b ^ 3) 0 5 = -b ^ 9 := by
    rw [show (5 : ℤ) = 2 * 2 + 1 by norm_num, normEDS_odd]
    simp only [show (2 + 2 : ℤ) = 4 by norm_num, show (2 - 1 : ℤ) = 1 by norm_num,
      show (2 + 1 : ℤ) = 3 by norm_num, h4, normEDS_three, normEDS_two, normEDS_one]
    ring
  have h6 : normEDS b (b ^ 3) 0 6 = -b ^ 13 := by
    apply mul_right_cancel₀ hb
    rw [show (6 : ℤ) = 2 * 3 by norm_num, normEDS_even]
    simp only [show (3 + 2 : ℤ) = 5 by norm_num, show (3 - 1 : ℤ) = 2 by norm_num,
      show (3 - 2 : ℤ) = 1 by norm_num, show (3 + 1 : ℤ) = 4 by norm_num,
      h5, h4, normEDS_three, normEDS_two, normEDS_one]
    ring
  have h7 : normEDS b (b ^ 3) 0 7 = -b ^ 18 := by
    rw [show (7 : ℤ) = 2 * 3 + 1 by norm_num, normEDS_odd]
    simp only [show (3 + 2 : ℤ) = 5 by norm_num, show (3 - 1 : ℤ) = 2 by norm_num,
      show (3 + 1 : ℤ) = 4 by norm_num, h5, h4, normEDS_three, normEDS_two]
    ring
  have h10 : normEDS b (b ^ 3) 0 10 = b ^ 37 := by
    apply mul_right_cancel₀ hb
    rw [show (10 : ℤ) = 2 * 5 by norm_num, normEDS_even]
    simp only [show (5 + 2 : ℤ) = 7 by norm_num, show (5 - 1 : ℤ) = 4 by norm_num,
      show (5 - 2 : ℤ) = 3 by norm_num, show (5 + 1 : ℤ) = 6 by norm_num,
      h7, h6, h5, h4, normEDS_three]
    ring
  exact ⟨hΔ, hψ2, hΨ3, hpre4, (hψ_eds 4).trans h4, (hψ_eds 5).trans h5, (hψ_eds 10).trans h10⟩

private theorem exists_y1CoordRing_rat_levelFour_point {b : ℚ} (hb : b ≠ 0)
    (hΔb : 1 - 16 * b ≠ 0) :
    ∃ ψ : Y1CoordRing ℚ 4 →ₐ[ℚ] ℚ,
      ψ (y1CoordA ℚ 4 (by omega)) = 1 ∧ ψ (y1CoordB ℚ 4 (by omega)) = b := by
  have h4Q : IsUnit (4 : ℚ) := by norm_num
  let W := WeierstrassCurve.tateNormalForm (1 : ℚ) b
  obtain ⟨hΔ, hψ2, hΨ3, _, hψ4, _, _⟩ := evalEval_ψ_tateNormalForm_one_exact hb
  have hΔ_u : IsUnit W.Δ := by
    rw [hΔ, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero 4 hb) hΔb
  have _ : W.IsElliptic := ⟨hΔ_u⟩
  have hord4 :
      addOrderOf (TauCeti.PointedWeierstrassCurve.tateNormalForm (1 : ℚ) hb).point = 4 := by
    rw [TauCeti.PointedWeierstrassCurve.tateNormalForm_def]
    dsimp only
    have hkill4 : (4 : ℕ) • Affine.Point.some (W' := W.toAffine) 0 0
        (WeierstrassCurve.nonsingular_tateNormalForm_zero 1 hb) = 0 := by
      have hz := zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
        (zsmul_eq_zero_of_evalEval_ψ_eq_zero W
          (WeierstrassCurve.nonsingular_tateNormalForm_zero 1 hb) 4 hψ4)
      rwa [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, natCast_zsmul] at hz
    refine (addOrderOf_eq_iff (by norm_num)).mpr ⟨hkill4, fun m hm4 hm0 hmkill ↦ ?_⟩
    have hψm := evalEval_ψ_eq_zero_of_zsmul_eq_zero W
      (WeierstrassCurve.nonsingular_tateNormalForm_zero 1 hb) (m : ℤ) (by
        rw [zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul]
        exact hmkill)
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp at hψm
    · rw [show ((2 : ℕ) : ℤ) = 2 by rfl, WeierstrassCurve.ψ_two, hψ2] at hψm
      exact hb hψm
    · rw [show ((3 : ℕ) : ℤ) = 3 by rfl, WeierstrassCurve.ψ_three, Polynomial.evalEval_C,
        hΨ3] at hψm
      exact pow_ne_zero 3 hb hψm
  have hmem : ((1 : ℚ), b) ∈ TauCeti.PointedWeierstrassCurve.tateNormalFormExactOrder ℚ 4 := by
    rw [TauCeti.PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff]
    refine ⟨hb, (TauCeti.PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ⟨?_, hord4⟩⟩
    rw [TauCeti.PointedWeierstrassCurve.tateNormalForm_curve]
    exact inferInstance
  obtain ⟨ψ, ⟨hψA, hψB⟩, -⟩ :=
    existsUnique_y1CoordRing_algHom_of_tateNormalFormExactOrder ℚ 4 (by omega) h4Q hmem
  exact ⟨ψ, hψA, hψB⟩

private theorem eval_y1SiegelUnit_levelFour_five {b : ℚ} (hb : b ≠ 0)
    (ψ : Y1CoordRing ℚ 4 →ₐ[ℚ] ℚ)
    (hψA : ψ (y1CoordA ℚ 4 (by omega)) = 1) (hψB : ψ (y1CoordB ℚ 4 (by omega)) = b) :
    have h4Q : IsUnit (4 : ℚ) := by norm_num
    have hc : Nat.Coprime 5 (6 * 4) := by norm_num
    have h1 : ¬((4 : ℤ) ∣ (1 : ℤ)) := by omega
    have h2 : ¬((4 : ℤ) ∣ (2 : ℤ)) := by omega
    ψ (y1SiegelUnit ℚ 4 (by omega) h4Q 5 hc 1 h1 : Y1CoordRing ℚ 4) =
        -(1 - 16 * b) ^ 2 / b ∧
      ψ (y1SiegelUnit ℚ 4 (by omega) h4Q 5 hc 2 h2 : Y1CoordRing ℚ 4) =
        (1 - 16 * b) ^ 2 / b ^ 4 := by
  intro h4Q hc h1 h2
  let W := WeierstrassCurve.tateNormalForm (1 : ℚ) b
  obtain ⟨hΔ, hψ2, _, _, _, hψ5, hψ10⟩ := evalEval_ψ_tateNormalForm_one_exact hb
  have hψW : (y1UniversalCurve ℚ 4 (by omega)).map ψ.toRingHom = W := by
    rw [y1UniversalCurve_def, WeierstrassCurve.map_tateNormalForm]
    exact congrArg₂ WeierstrassCurve.tateNormalForm hψA hψB
  have hmap_Δ : ψ (y1UniversalCurve ℚ 4 (by omega)).Δ = W.Δ := by
    rw [← hψW, WeierstrassCurve.map_Δ]; rfl
  have hmap_ψ : ∀ k : ℤ, ψ (((y1UniversalCurve ℚ 4 (by omega)).ψ k).evalEval 0 0) =
      (W.ψ k).evalEval 0 0 := fun k ↦ by
    have hm := evalEval_ψ_map (y1UniversalCurve ℚ 4 (by omega)) ψ.toRingHom 0 0 k
    rw [hψW, map_zero] at hm
    exact hm.symm
  have hmul_eq : ∀ (a : ℤ) (ha : ¬((4 : ℤ) ∣ a)),
      ψ (y1SiegelUnit ℚ 4 (by omega) h4Q 5 hc a ha : Y1CoordRing ℚ 4) *
        (W.ψ (5 * a)).evalEval 0 0 =
        W.Δ ^ 2 * ((W.ψ a).evalEval 0 0) ^ 25 := fun a ha ↦ by
    have hmul_u : (y1SiegelUnit ℚ 4 (by omega) h4Q 5 hc a ha : Y1CoordRing ℚ 4) *
        (((y1UniversalCurve ℚ 4 (by omega)).ψ ((5 : ℕ) * a)).evalEval 0 0) =
        (-1 : Y1CoordRing ℚ 4) ^ ((5 - 1) / 2) *
          (y1UniversalCurve ℚ 4 (by omega)).Δ ^ ((5 ^ 2 - 1) / 12) *
          (((y1UniversalCurve ℚ 4 (by omega)).ψ a).evalEval 0 0) ^ (5 ^ 2) := by
      have hψ5a : IsUnit (((y1UniversalCurve ℚ 4 (by omega)).ψ ((5 : ℕ) * a)).evalEval 0 0) :=
        isUnit_y1UniversalCurve_evalEval_ψ ℚ 4 (by omega) h4Q ((5 : ℕ) * a)
          (not_dvd_mul_of_coprime hc ha)
      rw [y1SiegelUnit_def]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, coe_katoThetaSignUnit, IsUnit.unit_spec]
      rw [mul_assoc, mul_assoc,
        show ((hψ5a.unit⁻¹ : (Y1CoordRing ℚ 4)ˣ) : Y1CoordRing ℚ 4) *
          (((y1UniversalCurve ℚ 4 (by omega)).ψ ((5 : ℕ) * a)).evalEval 0 0) = 1 from by
            simpa only [IsUnit.unit_spec] using hψ5a.unit.inv_mul,
        mul_one, ← y1UniversalCurve_def]
    have hmap := congrArg ψ hmul_u
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_neg, map_one, hmap_Δ,
      hmap_ψ a, show ((5 : ℕ) : ℤ) * a = 5 * a by rfl, hmap_ψ (5 * a)] at hmap
    simpa only [show (5 - 1) / 2 = 2 by norm_num, show (5 ^ 2 - 1) / 12 = 2 by norm_num,
      show 5 ^ 2 = 25 by norm_num, even_two.neg_pow, one_pow, one_mul] using hmap
  constructor
  · have h := hmul_eq 1 h1
    rw [mul_one, WeierstrassCurve.ψ_one, Polynomial.evalEval_one, one_pow, mul_one, hψ5, hΔ] at h
    have hb9 : -b ^ 9 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 9 hb)
    apply mul_right_cancel₀ hb9
    rw [h]
    field_simp [hb]
  · have h := hmul_eq 2 h2
    rw [show (5 : ℤ) * 2 = 10 by norm_num, WeierstrassCurve.ψ_two, hψ2, hψ10, hΔ] at h
    have hb37 : b ^ 37 ≠ 0 := pow_ne_zero 37 hb
    apply mul_right_cancel₀ hb37
    rw [h]
    field_simp [hb]

/-- **Real-Hilbert Non-Triviality Witness in $K_2^{\mathrm{M}}(Y_1(4)_{\mathbb{Q}})$**:
specializing `beilinsonKatoZeta ℚ 4 _ _ 5 5 _ _ 1 1 _ _` to the rational point `(1, 1) ∈ Y₁(4)(ℚ)`
(`Δ = -15`, `{}_5 g_{4, 1} = -225 < 0`) and evaluating `realHilbertSymbolHom` gives `-1 ≠ 1`,
certifying `beilinsonKatoZeta ℚ 4 _ _ 5 5 _ _ 1 1 _ _ ≠ 0`. -/
theorem beilinsonKatoZeta_levelFour_realHilbert_nontrivial :
    have h4Q : IsUnit (4 : ℚ) := by norm_num
    have hc : Nat.Coprime 5 (6 * 4) := by norm_num
    have h1 : ¬((4 : ℤ) ∣ (1 : ℤ)) := by omega
    beilinsonKatoZeta ℚ 4 (by omega) h4Q 5 5 hc hc 1 1 h1 h1 ≠ 0 := by
  intro h4Q hc h1 h0
  obtain ⟨ψ, hψA, hψB⟩ :=
    exists_y1CoordRing_rat_levelFour_point (b := 1) (by norm_num) (by norm_num)
  have hval := (eval_y1SiegelUnit_levelFour_five (b := 1) (by norm_num) ψ hψA hψB).1
  norm_num at hval
  have hpush : MilnorKGroup.map 2 ψ.toRingHom
      (beilinsonKatoZeta ℚ 4 (by omega) h4Q 5 5 hc hc 1 1 h1 h1) = 0 := by
    rw [h0, map_zero]
  rw [beilinsonKatoZeta_def, MilnorKGroup.map_symbol₂] at hpush
  have hu : Units.map (ψ.toRingHom : Y1CoordRing ℚ 4 →* ℚ)
      (y1SiegelUnit ℚ 4 (by omega) h4Q 5 hc 1 h1) = Units.mk0 (-225 : ℚ) (by norm_num) := by
    ext
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Units.val_mk0] using hval
  rw [hu] at hpush
  have hhilb := congrArg (fun x ↦ realHilbertSymbolHom (Multiplicative.ofAdd x)) hpush
  rw [realHilbertSymbolHom_ofAdd_symbol₂, ofAdd_zero, map_one] at hhilb
  have hneg : TauCeti.hilbertSymbol
      (Units.map (Rat.castHom ℝ : ℚ →* ℝ) (Units.mk0 (-225 : ℚ) (by norm_num)))
      (Units.map (Rat.castHom ℝ : ℚ →* ℝ) (Units.mk0 (-225 : ℚ) (by norm_num))) = -1 := by
    rw [TauCeti.hilbertSymbol_real_eq_neg_one_iff]
    constructor <;> simp
  rw [hneg] at hhilb
  have hne : (-1 : ℤˣ) ≠ 1 := by
    intro heq
    have h1z := congrArg Units.val heq
    norm_num at h1z
  exact hne hhilb

/-- **Off-Diagonal Non-$2$-Torsion Witness in $K_2^{\mathrm{M}}(Y_1(4)_{\mathbb{Q}})$**:
specializing `z = beilinsonKatoZeta ℚ 4 _ _ 5 5 _ _ 1 2 _ _` to `(1, 2) ∈ Y₁(4)(ℚ)`
(`Δ = -496 = -16 · 31`, `{}_5 g_{4, 1} = -31² / 2`, `{}_5 g_{4, 2} = 31² / 16`) and applying
the $31$-adic Bass–Tate tame residue `padicTameHom 31` yields `(2 : (ZMod 31)ˣ)` (of order `5`),
certifying simultaneously `z ≠ 0` AND `2 • z ≠ 0` (contrasting with diagonal $2$-torsion
`2 • z(1, 1) = 0`). -/
theorem beilinsonKatoZeta_levelFour_tame31_nonTwoTorsion :
    have h4Q : IsUnit (4 : ℚ) := by norm_num
    have hc : Nat.Coprime 5 (6 * 4) := by norm_num
    have h1 : ¬((4 : ℤ) ∣ (1 : ℤ)) := by omega
    have h2 : ¬((4 : ℤ) ∣ (2 : ℤ)) := by omega
    beilinsonKatoZeta ℚ 4 (by omega) h4Q 5 5 hc hc 1 2 h1 h2 ≠ 0 ∧
      2 • beilinsonKatoZeta ℚ 4 (by omega) h4Q 5 5 hc hc 1 2 h1 h2 ≠ 0 := by
  intro h4Q hc h1 h2
  have _ : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  obtain ⟨ψ, hψA, hψB⟩ :=
    exists_y1CoordRing_rat_levelFour_point (b := 2) (by norm_num) (by norm_num)
  obtain ⟨hval1, hval2⟩ :=
    eval_y1SiegelUnit_levelFour_five (b := 2) (by norm_num) ψ hψA hψB
  norm_num at hval1 hval2
  set z := beilinsonKatoZeta ℚ 4 (by omega) h4Q 5 5 hc hc 1 2 h1 h2
  have hpush_eq : MilnorKGroup.map 2 ψ.toRingHom z =
      symbol₂ (Units.mk0 (-961 / 2 : ℚ) (by norm_num))
        (Units.mk0 (961 / 16 : ℚ) (by norm_num)) := by
    dsimp only [z]
    rw [beilinsonKatoZeta_def, MilnorKGroup.map_symbol₂]
    congr 1
    · ext
      have hval1' : ψ (y1SiegelUnit ℚ 4 (by omega) h4Q 5 hc 1 h1 : Y1CoordRing ℚ 4) = -961 / 2 := by
        linarith
      simpa only [Units.coe_map, MonoidHom.coe_ofClass, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Units.val_mk0] using hval1'
    · ext
      simpa only [Units.coe_map, MonoidHom.coe_ofClass, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Units.val_mk0] using hval2
  have h2_unit : IsUnit (2 : ℤ_[31]) := by
    rw [PadicInt.isUnit_iff, show (2 : ℤ_[31]) = ((2 : ℕ) : ℤ_[31]) from rfl,
      PadicInt.norm_natCast_eq_one_iff]
    norm_num
  let u2 : ℤ_[31]ˣ := h2_unit.unit
  let u₀ : ℤ_[31]ˣ := -u2⁻¹
  let v₀ : ℤ_[31]ˣ := (u2 ^ 4)⁻¹
  have hu2_val : algebraMap ℤ_[31] ℚ_[31] (u2 : ℤ_[31]) = (2 : ℚ_[31]) := by
    change algebraMap ℤ_[31] ℚ_[31] (h2_unit.unit : ℤ_[31]) = 2
    simp only [IsUnit.unit_spec, map_ofNat]
  have hp31_ne : algebraMap ℤ_[31] ℚ_[31] (31 : ℤ_[31]) ≠ 0 := by
    simp
  have hu_fact : Units.map (algebraMap ℚ ℚ_[31] : ℚ →* ℚ_[31])
      (Units.mk0 (-961 / 2 : ℚ) (by norm_num)) =
      Units.map (algebraMap ℤ_[31] ℚ_[31] : ℤ_[31] →* ℚ_[31]) u₀ *
        (Units.mk0 (algebraMap ℤ_[31] ℚ_[31] (31 : ℤ_[31])) hp31_ne) ^ (2 : ℤ) := by
    ext
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul,
      Units.val_zpow_eq_zpow_val, Units.val_mk0, u₀, Units.val_neg, map_neg, map_div₀, map_ofNat]
    have hu2_inv : algebraMap ℤ_[31] ℚ_[31] (↑u2⁻¹ : ℤ_[31]) = (2 : ℚ_[31])⁻¹ := by
      have hmul : algebraMap ℤ_[31] ℚ_[31] (↑u2⁻¹ : ℤ_[31]) * (2 : ℚ_[31]) = 1 := by
        rw [← hu2_val, ← map_mul]
        simp
      exact eq_inv_of_mul_eq_one_left hmul
    rw [hu2_inv]
    norm_num
  have hv_fact : Units.map (algebraMap ℚ ℚ_[31] : ℚ →* ℚ_[31])
      (Units.mk0 (961 / 16 : ℚ) (by norm_num)) =
      Units.map (algebraMap ℤ_[31] ℚ_[31] : ℤ_[31] →* ℚ_[31]) v₀ *
        (Units.mk0 (algebraMap ℤ_[31] ℚ_[31] (31 : ℤ_[31])) hp31_ne) ^ (2 : ℤ) := by
    ext
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul,
      Units.val_zpow_eq_zpow_val, Units.val_mk0, v₀, map_div₀, map_ofNat]
    have hu16_inv : algebraMap ℤ_[31] ℚ_[31] (↑(u2 ^ 4)⁻¹ : ℤ_[31]) = (16 : ℚ_[31])⁻¹ := by
      have hmul : algebraMap ℤ_[31] ℚ_[31] (↑(u2 ^ 4)⁻¹ : ℤ_[31]) * (16 : ℚ_[31]) = 1 := by
        have h16 : (16 : ℚ_[31]) = algebraMap ℤ_[31] ℚ_[31] (↑(u2 ^ 4) : ℤ_[31]) := by
          rw [Units.val_pow_eq_pow_val, map_pow, hu2_val]
          norm_num
        rw [h16, ← map_mul,
          show (↑(u2 ^ 4)⁻¹ : ℤ_[31]) * ((u2 ^ 4 : ℤ_[31]ˣ) : ℤ_[31]) = 1 from (u2 ^ 4).inv_mul,
          map_one]
      exact eq_inv_of_mul_eq_one_left hmul
    rw [hu16_inv]
    norm_num
  have htame := padicTameHom_ofAdd_symbol₂_eq_tameSteinbergSymbol 31
    (Units.mk0 (-961 / 2 : ℚ) (by norm_num)) (Units.mk0 (961 / 16 : ℚ) (by norm_num))
    2 2 u₀ v₀ hu_fact hv_fact
  have htame_val : (padicTameHom 31 (Multiplicative.ofAdd
      (MilnorKGroup.map 2 ψ.toRingHom z)) : ZMod 31) = 2 := by
    rw [hpush_eq, htame]
    have hu2_mod : PadicInt.toZMod (u2 : ℤ_[31]) = (2 : ZMod 31) := by
      change PadicInt.toZMod (2 : ℤ_[31]) = 2
      exact map_ofNat PadicInt.toZMod 2
    have hneg1 : (-1 : ZMod 31) = 30 := by
      rw [neg_eq_iff_add_eq_zero]
      rfl
    have hu₀_mod : (Units.map (PadicInt.toZMod (p := 31)).toMonoidHom u₀ : ZMod 31) = 15 := by
      have h1 : (Units.map (PadicInt.toZMod (p := 31)).toMonoidHom u₀ : ZMod 31) * 2 = -1 := by
        rw [← hu2_mod]
        change PadicInt.toZMod (-↑u2⁻¹ : ℤ_[31]) * PadicInt.toZMod (u2 : ℤ_[31]) = -1
        rw [map_neg, neg_mul, ← map_mul,
          show (↑u2⁻¹ : ℤ_[31]) * (u2 : ℤ_[31]) = 1 from u2.inv_mul, map_one]
      have h2_inv : (16 : ZMod 31) * 2 = 1 := rfl
      calc (Units.map (PadicInt.toZMod (p := 31)).toMonoidHom u₀ : ZMod 31)
          = (Units.map (PadicInt.toZMod (p := 31)).toMonoidHom u₀ : ZMod 31) * 2 * 16 := by
            rw [mul_assoc, mul_comm (2 : ZMod 31) 16, h2_inv, mul_one]
        _ = (-1 : ZMod 31) * 16 := by rw [h1]
        _ = 15 := by rw [hneg1]; rfl
    have hv₀_mod : (Units.map (PadicInt.toZMod (p := 31)).toMonoidHom v₀ : ZMod 31) = 2 := by
      have h1 : (Units.map (PadicInt.toZMod (p := 31)).toMonoidHom v₀ : ZMod 31) * 16 = 1 := by
        have h16 : (16 : ZMod 31) = PadicInt.toZMod ((u2 ^ 4 : ℤ_[31]ˣ) : ℤ_[31]) := by
          rw [Units.val_pow_eq_pow_val, map_pow, hu2_mod]; rfl
        rw [h16]
        change PadicInt.toZMod (↑(u2 ^ 4)⁻¹ : ℤ_[31]) *
          PadicInt.toZMod ((u2 ^ 4 : ℤ_[31]ˣ) : ℤ_[31]) = 1
        rw [← map_mul,
          show (↑(u2 ^ 4)⁻¹ : ℤ_[31]) * ((u2 ^ 4 : ℤ_[31]ˣ) : ℤ_[31]) = 1 from (u2 ^ 4).inv_mul,
          map_one]
      have h16_inv : (2 : ZMod 31) * 16 = 1 := rfl
      calc (Units.map (PadicInt.toZMod (p := 31)).toMonoidHom v₀ : ZMod 31)
          = (Units.map (PadicInt.toZMod (p := 31)).toMonoidHom v₀ : ZMod 31) * 16 * 2 := by
            rw [mul_assoc, mul_comm (16 : ZMod 31) 2, h16_inv, mul_one]
        _ = 1 * 2 := by rw [h1]
        _ = 2 := one_mul _
    change (((-1 : (ZMod 31)ˣ) ^ ((2 : ℤ) * 2) *
      (Units.map (PadicInt.toZMod (p := 31)).toMonoidHom u₀) ^ (2 : ℤ) *
      (Units.map (PadicInt.toZMod (p := 31)).toMonoidHom v₀) ^ (-(2 : ℤ)) : (ZMod 31)ˣ) :
      ZMod 31) = 2
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one,
      hu₀_mod, hv₀_mod]
    have h2_inv : (2 : ZMod 31)⁻¹ = 16 := by
      have h216 : (2 : ZMod 31) * 16 = 1 := rfl
      exact inv_eq_of_mul_eq_one_right h216
    rw [show ((-2 : ℤ)) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, ← inv_pow, h2_inv,
      show (2 * 2 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hneg1]
    simp only [pow_succ, pow_zero, one_mul]
    rfl
  have h2z_ne : 2 • z ≠ 0 := by
    intro h2z
    have h1 := congrArg (fun x ↦
      (padicTameHom 31 (Multiplicative.ofAdd (MilnorKGroup.map 2 ψ.toRingHom x)) : ZMod 31)) h2z
    rw [map_nsmul, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, htame_val, map_zero,
      ofAdd_zero, map_one, Units.val_one] at h1
    have hv := congrArg ZMod.val h1
    change 4 = 1 at hv
    omega
  exact ⟨fun hz ↦ h2z_ne (by rw [hz, smul_zero]), h2z_ne⟩

end FunctionFieldAndRegulators

end PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

end
