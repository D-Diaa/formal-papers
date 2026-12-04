/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.FixedPoints

/-!
# Fixed-Point Calculus on Complete Lattices

This module provides unbundled least and greatest fixed-point operators `PaperLib.Order.lfp`,
`PaperLib.Order.gfp`, and polarity-indexed `PaperLib.Order.fix` on arbitrary self-maps of a
complete lattice, together with the full equational fixed-point calculus (computation, constant,
rolling, square, monotonicity, diagonal, unfolding, solve, and Beki\v{c} identities) and
mixed-sign fixed-point inequalities (including the Beki\v{c} inequalities) and strictness
witnesses.

Because `PaperLib.Order.lfp` and `PaperLib.Order.gfp` are defined directly on arbitrary functions
`U → U` (without bundling monotonicity into `OrderHom`), they support recursive semantics of
fixpoint equation systems over non-monotone equations while reducing cleanly to `OrderHom.lfp`
and `OrderHom.gfp` whenever the operator is monotone.

## Main declarations

- `PaperLib.Order.FixSign`: binary fixed-point polarity (`mu` for least, `nu` for greatest) with
  involution `PaperLib.Order.FixSign.dual`.
- `PaperLib.Order.lfp`, `PaperLib.Order.gfp`, `PaperLib.Order.fix`: unbundled extremal fixed-point
  operators on a complete lattice, with induction principles (`PaperLib.Order.lfp_le`,
  `PaperLib.Order.le_gfp`), unconditional monotonicity (`PaperLib.Order.lfp_mono`,
  `PaperLib.Order.gfp_mono`, `PaperLib.Order.fix_mono`), order duality
  (`PaperLib.Order.lfp_toDual`, `PaperLib.Order.gfp_toDual`, `PaperLib.Order.fix_toDual`), and
  bridges to `OrderHom.lfp` and `OrderHom.gfp`.
- **Equational fixed-point calculus**: `PaperLib.Order.apply_fix`, `PaperLib.Order.fix_const`,
  `PaperLib.Order.fix_comp`, `PaperLib.Order.fix_comp_self`, `PaperLib.Order.fix_diag`,
  `PaperLib.Order.fix_unfold`, `PaperLib.Order.fix_solve`, and `PaperLib.Order.fix_bekic` (plus
  `lfp` and `gfp` specializations where convenient).
- **Mixed-sign inequalities and strictness**: `PaperLib.Order.lfp_le_gfp`,
  `PaperLib.Order.lfp_id_le`, `PaperLib.Order.le_gfp_id`, `PaperLib.Order.lfp_gfp_le_gfp_lfp`,
  `PaperLib.Order.lfp_bekic_le`, `PaperLib.Order.gfp_bekic_ge`, and strict-inequality witnesses
  `PaperLib.Order.lfp_id_lt_gfp_id_bool`, `PaperLib.Order.lfp_gfp_lt_gfp_lfp_prod_bool`, and
  `PaperLib.Order.lfp_bekic_lt_bool`.

## References

- A. Tarski, *A lattice-theoretical fixpoint theorem and its applications*, Pacific J. Math.
  **5** (1955), 285–309. DOI: `10.2140/pjm.1955.5.285`.
- H. Bekić, *Definable operations in general algebras, and the theory of automata and flowcharts*,
  Lecture Notes in Computer Science **177**, Springer, 1984. DOI: `10.1007/BFb0048939`.
- S. L. Bloom and Z. Ésik, *Iteration Theories*, Springer, 1993.
  DOI: `10.1007/978-3-642-78034-9`.
- A. Arnold and D. Niwiński, *Rudiments of μ-Calculus*, Studies in Logic and the Foundations of
  Mathematics **146**, Elsevier, 2001. DOI: `10.1016/s0049-237x(01)x8001-4`.
-/

public section

namespace PaperLib.Order

/-- Fixed-point polarity indicating either a least fixed point (`mu`) or a greatest fixed point
(`nu`). -/
inductive FixSign : Type
  /-- Least fixed-point polarity $\mu$. -/
  | mu
  /-- Greatest fixed-point polarity $\nu$. -/
  | nu
  deriving DecidableEq, Repr

namespace FixSign

/-- Order-dual fixed-point polarity swapping `mu` and `nu`. -/
@[expose]
def dual : FixSign → FixSign
  | .mu => .nu
  | .nu => .mu

@[simp, grind =]
theorem dual_mu : dual .mu = .nu := rfl

@[simp, grind =]
theorem dual_nu : dual .nu = .mu := rfl

@[simp, grind =]
theorem dual_dual (σ : FixSign) : σ.dual.dual = σ := by
  cases σ <;> rfl

/-- `PaperLib.Order.FixSign.dual` is involutive. -/
theorem dual_involutive : Function.Involutive dual := dual_dual

end FixSign

section ExtremalOperators

variable {U : Type*} [CompleteLattice U]

/-- The least fixed-point operator $\mu(F) := \bigwedge \{ x \in U \mid F(x) \le x \}$ defined
on arbitrary (not necessarily monotone) self-maps $F : U \to U$ of a complete lattice. -/
@[expose]
def lfp (F : U → U) : U :=
  sInf {x : U | F x ≤ x}

/-- The greatest fixed-point operator $\nu(F) := \bigvee \{ x \in U \mid x \le F(x) \}$ defined
on arbitrary (not necessarily monotone) self-maps $F : U \to U$ of a complete lattice. -/
@[expose]
def gfp (F : U → U) : U :=
  sSup {x : U | x ≤ F x}

/-- Polarity-indexed extremal fixed-point operator on arbitrary self-maps of a complete lattice:
`fix .mu F = lfp F` and `fix .nu F = gfp F`. -/
@[expose]
def fix : FixSign → (U → U) → U
  | .mu, F => lfp F
  | .nu, F => gfp F

/-- Definitional unfolding of `PaperLib.Order.lfp`. -/
theorem lfp_def (F : U → U) : lfp F = sInf {x : U | F x ≤ x} := rfl

/-- Definitional unfolding of `PaperLib.Order.gfp`. -/
theorem gfp_def (F : U → U) : gfp F = sSup {x : U | x ≤ F x} := rfl

@[simp, grind =]
theorem fix_mu (F : U → U) : fix .mu F = lfp F := rfl

@[simp, grind =]
theorem fix_nu (F : U → U) : fix .nu F = gfp F := rfl

/-- Least fixed-point induction: if $F(x) \le x$, then $\mu(F) \le x$. -/
theorem lfp_le {F : U → U} {x : U} (hx : F x ≤ x) : lfp F ≤ x :=
  sInf_le hx

/-- Lower-bound characterization of `PaperLib.Order.lfp`. -/
theorem le_lfp {F : U → U} {x : U} (hx : ∀ y, F y ≤ y → x ≤ y) : x ≤ lfp F :=
  le_sInf hx

/-- Greatest fixed-point induction: if $x \le F(x)$, then $x \le \nu(F)$. -/
theorem le_gfp {F : U → U} {x : U} (hx : x ≤ F x) : x ≤ gfp F :=
  le_sSup hx

/-- Upper-bound characterization of `PaperLib.Order.gfp`. -/
theorem gfp_le {F : U → U} {x : U} (hx : ∀ y, y ≤ F y → y ≤ x) : gfp F ≤ x :=
  sSup_le hx

/-- `PaperLib.Order.lfp` is monotone in the pointwise order on `U → U` (without requiring
monotonicity of the arguments). -/
theorem lfp_mono {F G : U → U} (h : F ≤ G) : lfp F ≤ lfp G :=
  le_lfp fun y hy ↦ lfp_le ((h y).trans hy)

/-- `PaperLib.Order.gfp` is monotone in the pointwise order on `U → U` (without requiring
monotonicity of the arguments). -/
theorem gfp_mono {F G : U → U} (h : F ≤ G) : gfp F ≤ gfp G :=
  gfp_le fun y hy ↦ le_gfp (hy.trans (h y))

/-- For every polarity $\sigma$, `PaperLib.Order.fix σ` is monotone in the pointwise order on
`U → U`. -/
theorem fix_mono (σ : FixSign) {F G : U → U} (h : F ≤ G) : fix σ F ≤ fix σ G := by
  cases σ
  · exact lfp_mono h
  · exact gfp_mono h

/-- `PaperLib.Order.fix σ` as a monotone function `(U → U) → U`. -/
theorem monotone_fix (σ : FixSign) : Monotone (fix σ : (U → U) → U) :=
  fun _ _ h ↦ fix_mono σ h

/-- Order duality: `lfp` on `Uᵒᵈ` equals `gfp` on `U`. -/
theorem lfp_toDual (F : U → U) :
    lfp (fun x : Uᵒᵈ ↦ OrderDual.toDual (F (OrderDual.ofDual x))) =
      OrderDual.toDual (gfp F) :=
  rfl

/-- Order duality: `gfp` on `Uᵒᵈ` equals `lfp` on `U`. -/
theorem gfp_toDual (F : U → U) :
    gfp (fun x : Uᵒᵈ ↦ OrderDual.toDual (F (OrderDual.ofDual x))) =
      OrderDual.toDual (lfp F) :=
  rfl

/-- Order duality for `PaperLib.Order.fix`: dualizing the lattice dualizes the polarity. -/
theorem fix_toDual (σ : FixSign) (F : U → U) :
    fix σ (fun x : Uᵒᵈ ↦ OrderDual.toDual (F (OrderDual.ofDual x))) =
      OrderDual.toDual (fix σ.dual F) := by
  cases σ <;> rfl

/-- Compatibility of `PaperLib.Order.lfp` with Mathlib's `OrderHom.lfp` for monotone maps. -/
theorem lfp_eq_orderHom_lfp {F : U → U} (hF : Monotone F) :
    lfp F = (⟨F, hF⟩ : U →o U).lfp :=
  rfl

/-- Compatibility of `PaperLib.Order.gfp` with Mathlib's `OrderHom.gfp` for monotone maps. -/
theorem gfp_eq_orderHom_gfp {F : U → U} (hF : Monotone F) :
    gfp F = (⟨F, hF⟩ : U →o U).gfp :=
  rfl

/-- Monotonicity of a function `U → U` is invariant under passing to the order dual `Uᵒᵈ`. -/
private theorem monotone_dual_map {F : U → U} (hF : Monotone F) :
    Monotone (fun x : Uᵒᵈ ↦ OrderDual.toDual (F (OrderDual.ofDual x))) :=
  fun _ _ h ↦ hF h

/-- Monotonicity of a binary function `U × U → U` is invariant under passing to `Uᵒᵈ`. -/
private theorem monotone_dual_bin {H : U × U → U} (hH : Monotone H) :
    Monotone (fun p : Uᵒᵈ × Uᵒᵈ ↦
      OrderDual.toDual (H (OrderDual.ofDual p.1, OrderDual.ofDual p.2))) :=
  fun _ _ h ↦ hH ⟨h.1, h.2⟩

end ExtremalOperators

section EquationalCalculus

variable {U : Type*} [CompleteLattice U]

/-- Computation rule for `PaperLib.Order.lfp`: $F(\mu(F)) = \mu(F)$ for monotone $F$. -/
theorem apply_lfp {F : U → U} (hF : Monotone F) : F (lfp F) = lfp F :=
  (⟨F, hF⟩ : U →o U).map_lfp

/-- Computation rule for `PaperLib.Order.gfp`: $F(\nu(F)) = \nu(F)$ for monotone $F$. -/
theorem apply_gfp {F : U → U} (hF : Monotone F) : F (gfp F) = gfp F :=
  (⟨F, hF⟩ : U →o U).map_gfp

/-- Computation rule: $F(\sigma(F)) = \sigma(F)$ for any polarity $\sigma$ and monotone $F$. -/
theorem apply_fix (σ : FixSign) {F : U → U} (hF : Monotone F) : F (fix σ F) = fix σ F := by
  cases σ
  · exact apply_lfp hF
  · exact apply_gfp hF

/-- Constant rule for `PaperLib.Order.lfp`: $\mu x.\, a = a$. -/
@[simp]
theorem lfp_const (a : U) : lfp (fun _ ↦ a) = a :=
  (apply_lfp (fun _ _ _ ↦ le_rfl)).symm

/-- Constant rule for `PaperLib.Order.gfp`: $\nu x.\, a = a$. -/
@[simp]
theorem gfp_const (a : U) : gfp (fun _ ↦ a) = a :=
  (apply_gfp (fun _ _ _ ↦ le_rfl)).symm

/-- Constant rule: $\sigma x.\, a = a$ for any polarity $\sigma$ and element $a \in U$. -/
@[simp]
theorem fix_const (σ : FixSign) (a : U) : fix σ (fun _ ↦ a) = a := by
  cases σ
  · exact lfp_const a
  · exact gfp_const a

/-- Rolling rule for `PaperLib.Order.lfp`: $\mu x.\, F(G(x)) = F(\mu x.\, G(F(x)))$ for
monotone $F, G$. -/
theorem lfp_comp {F G : U → U} (hF : Monotone F) (hG : Monotone G) :
    lfp (fun x ↦ F (G x)) = F (lfp (fun x ↦ G (F x))) :=
  ((⟨F, hF⟩ : U →o U).map_lfp_comp (⟨G, hG⟩ : U →o U)).symm

/-- Rolling rule for `PaperLib.Order.gfp`: $\nu x.\, F(G(x)) = F(\nu x.\, G(F(x)))$ for
monotone $F, G$. -/
theorem gfp_comp {F G : U → U} (hF : Monotone F) (hG : Monotone G) :
    gfp (fun x ↦ F (G x)) = F (gfp (fun x ↦ G (F x))) :=
  ((⟨F, hF⟩ : U →o U).map_gfp_comp (⟨G, hG⟩ : U →o U)).symm

/-- Rolling rule: $\sigma x.\, F(G(x)) = F(\sigma x.\, G(F(x)))$ for monotone $F, G$. -/
theorem fix_comp (σ : FixSign) {F G : U → U} (hF : Monotone F) (hG : Monotone G) :
    fix σ (fun x ↦ F (G x)) = F (fix σ (fun x ↦ G (F x))) := by
  cases σ
  · exact lfp_comp hF hG
  · exact gfp_comp hF hG

/-- Square rule for `PaperLib.Order.lfp`: $\mu x.\, F(F(x)) = \mu x.\, F(x)$ for monotone $F$. -/
theorem lfp_comp_self {F : U → U} (hF : Monotone F) :
    lfp (fun x ↦ F (F x)) = lfp F := by
  apply le_antisymm
  · refine lfp_le ?_
    rw [apply_lfp hF, apply_lfp hF]
  · refine lfp_le ?_
    exact (lfp_comp hF hF).symm.le

/-- Square rule for `PaperLib.Order.gfp`: $\nu x.\, F(F(x)) = \nu x.\, F(x)$ for monotone $F$. -/
theorem gfp_comp_self {F : U → U} (hF : Monotone F) :
    gfp (fun x ↦ F (F x)) = gfp F :=
  OrderDual.toDual_inj.mp (lfp_comp_self (monotone_dual_map hF))

/-- Square rule: $\sigma x.\, F(F(x)) = \sigma x.\, F(x)$ for any polarity $\sigma$ and
monotone $F$. -/
theorem fix_comp_self (σ : FixSign) {F : U → U} (hF : Monotone F) :
    fix σ (fun x ↦ F (F x)) = fix σ F := by
  cases σ
  · exact lfp_comp_self hF
  · exact gfp_comp_self hF

/-- Diagonal rule for `PaperLib.Order.lfp`:
$\mu x.\, H(x, x) = \mu x.\, \mu y.\, H(x, y)$ for monotone $H : U \times U \to U$. -/
theorem lfp_diag {H : U × U → U} (hH : Monotone H) :
    lfp (fun x ↦ H (x, x)) = lfp (fun x ↦ lfp (fun y ↦ H (x, y))) := by
  have hdiag : Monotone (fun x ↦ H (x, x)) := fun _ _ h ↦ hH ⟨h, h⟩
  have houter : Monotone (fun x ↦ lfp (fun y ↦ H (x, y))) :=
    fun _ _ h ↦ lfp_mono fun y ↦ hH ⟨h, le_rfl⟩
  apply le_antisymm
  · set a := lfp (fun x ↦ lfp (fun y ↦ H (x, y)))
    have ha : lfp (fun y ↦ H (a, y)) = a := apply_lfp houter
    have hinner : Monotone (fun y ↦ H (a, y)) := fun _ _ h ↦ hH ⟨le_rfl, h⟩
    refine lfp_le (le_of_eq ?_)
    calc
      H (a, a) = H (a, lfp (fun y ↦ H (a, y))) := by rw [ha]
      _ = lfp (fun y ↦ H (a, y)) := apply_lfp hinner
      _ = a := ha
  · refine lfp_le (lfp_le ?_)
    exact (apply_lfp hdiag).le

/-- Diagonal rule for `PaperLib.Order.gfp`:
$\nu x.\, H(x, x) = \nu x.\, \nu y.\, H(x, y)$ for monotone $H : U \times U \to U$. -/
theorem gfp_diag {H : U × U → U} (hH : Monotone H) :
    gfp (fun x ↦ H (x, x)) = gfp (fun x ↦ gfp (fun y ↦ H (x, y))) :=
  OrderDual.toDual_inj.mp (lfp_diag (monotone_dual_bin hH))

/-- Diagonal rule: $\sigma x.\, H(x, x) = \sigma x.\, \sigma y.\, H(x, y)$ for monotone
$H : U \times U \to U$. -/
theorem fix_diag (σ : FixSign) {H : U × U → U} (hH : Monotone H) :
    fix σ (fun x ↦ H (x, x)) = fix σ (fun x ↦ fix σ (fun y ↦ H (x, y))) := by
  cases σ
  · exact lfp_diag hH
  · exact gfp_diag hH

/-- Unfolding rule: $\sigma x.\, H(x, x) = \sigma x.\, H(x, H(x, x))$ for monotone
$H : U \times U \to U$. -/
theorem fix_unfold (σ : FixSign) {H : U × U → U} (hH : Monotone H) :
    fix σ (fun x ↦ H (x, x)) = fix σ (fun x ↦ H (x, H (x, x))) := by
  have hH2 : Monotone (fun p : U × U ↦ H (p.1, H (p.1, p.2))) :=
    fun _ _ h ↦ hH ⟨h.1, hH ⟨h.1, h.2⟩⟩
  calc
    fix σ (fun x ↦ H (x, x))
        = fix σ (fun x ↦ fix σ (fun y ↦ H (x, y))) := fix_diag σ hH
    _ = fix σ (fun x ↦ fix σ (fun y ↦ H (x, H (x, y)))) := by
          congr 1
          ext x
          have hx : Monotone (fun y ↦ H (x, y)) := fun _ _ h ↦ hH ⟨le_rfl, h⟩
          exact (fix_comp_self σ hx).symm
    _ = fix σ (fun x ↦ H (x, H (x, x))) := (fix_diag σ hH2).symm

/-- Solve rule: $\sigma x.\, H(x, x) = \sigma x.\, H(x, \sigma y.\, H(y, y))$ for monotone
$H : U \times U \to U$. -/
theorem fix_solve (σ : FixSign) {H : U × U → U} (hH : Monotone H) :
    fix σ (fun x ↦ H (x, x)) = fix σ (fun x ↦ H (x, fix σ (fun y ↦ H (y, y)))) := by
  have hswap : Monotone (fun p : U × U ↦ H (p.2, p.1)) :=
    fun _ _ h ↦ hH ⟨h.2, h.1⟩
  have houter : Monotone (fun y ↦ fix σ (fun x ↦ H (x, y))) :=
    fun _ _ h ↦ fix_mono σ fun x ↦ hH ⟨le_rfl, h⟩
  calc
    fix σ (fun x ↦ H (x, x))
        = fix σ (fun y ↦ fix σ (fun x ↦ H (x, y))) := fix_diag σ hswap
    _ = fix σ (fun x ↦ H (x, fix σ (fun y ↦ fix σ (fun x ↦ H (x, y))))) :=
          (apply_fix σ houter).symm
    _ = fix σ (fun x ↦ H (x, fix σ (fun y ↦ H (y, y)))) := by
          rw [← fix_diag σ hswap]

/-- Beki\v{c} rule: for monotone $H, K : U \times U \to U$ and polarity $\sigma$,
$\sigma x.\, H(x, \sigma y.\, K(y, x)) =
  \sigma x.\, H(x, \sigma y.\, K(y, \sigma z.\, H(z, y)))$. -/
theorem fix_bekic (σ : FixSign) {H K : U × U → U} (hH : Monotone H) (hK : Monotone K) :
    fix σ (fun x ↦ H (x, fix σ (fun y ↦ K (y, x)))) =
      fix σ (fun x ↦ H (x, fix σ (fun y ↦ K (y, fix σ (fun z ↦ H (z, y)))))) := by
  let F : U → U := fun y ↦ fix σ (fun x ↦ H (x, y))
  let G : U → U := fun y ↦ fix σ (fun x ↦ K (x, y))
  have hF : Monotone F := fun _ _ h ↦ fix_mono σ fun x ↦ hH ⟨le_rfl, h⟩
  have hG : Monotone G := fun _ _ h ↦ fix_mono σ fun x ↦ hK ⟨le_rfl, h⟩
  have hHG : Monotone (fun p : U × U ↦ H (p.2, G p.1)) :=
    fun _ _ h ↦ hH ⟨h.2, hG h.1⟩
  have hKF : Monotone (fun p : U × U ↦ K (p.2, F p.1)) :=
    fun _ _ h ↦ hK ⟨h.2, hF h.1⟩
  calc
    fix σ (fun x ↦ H (x, fix σ (fun y ↦ K (y, x))))
        = fix σ (fun y ↦ F (G y)) := fix_diag σ hHG
    _ = F (fix σ (fun y ↦ G (F y))) := fix_comp σ hF hG
    _ = F (fix σ (fun y ↦ K (y, F y))) := by
          rw [← fix_diag σ hKF]

end EquationalCalculus

section MixedInequalities

variable {U : Type*} [CompleteLattice U]

/-- For every monotone self-map $F : U \to U$, $\mu(F) \le \nu(F)$. -/
theorem lfp_le_gfp {F : U → U} (hF : Monotone F) : lfp F ≤ gfp F :=
  lfp_le (apply_gfp hF).le

/-- The least fixed point of the identity map is below every element: $\mu x.\, x \le a$. -/
theorem lfp_id_le (a : U) : lfp (fun x ↦ x) ≤ a :=
  lfp_le le_rfl

/-- Every element is below the greatest fixed point of the identity map: $a \le \nu x.\, x$. -/
theorem le_gfp_id (a : U) : a ≤ gfp (fun x ↦ x) :=
  le_gfp le_rfl

/-- Mixed fixed-point exchange inequality: for monotone $H : U \times U \to U$,
$\mu x.\, \nu y.\, H(x, y) \le \nu y.\, \mu x.\, H(x, y)$. -/
theorem lfp_gfp_le_gfp_lfp {H : U × U → U} (hH : Monotone H) :
    lfp (fun x ↦ gfp (fun y ↦ H (x, y))) ≤ gfp (fun y ↦ lfp (fun x ↦ H (x, y))) := by
  let F : U → U := fun x ↦ gfp (fun y ↦ H (x, y))
  let G : U → U := fun y ↦ lfp (fun x ↦ H (x, y))
  have hF : Monotone F := fun _ _ h ↦ gfp_mono fun y ↦ hH ⟨h, le_rfl⟩
  have hG : Monotone G := fun _ _ h ↦ lfp_mono fun x ↦ hH ⟨le_rfl, h⟩
  have hFlfp : F (lfp F) = lfp F := apply_lfp hF
  have hHdiag : H (lfp F, lfp F) = lfp F := by
    have hinner : Monotone (fun y ↦ H (lfp F, y)) := fun _ _ h ↦ hH ⟨le_rfl, h⟩
    calc
      H (lfp F, lfp F) = H (lfp F, F (lfp F)) := by rw [hFlfp]
      _ = F (lfp F) := apply_gfp hinner
      _ = lfp F := hFlfp
  have hGlfp_le : G (lfp F) ≤ lfp F := lfp_le hHdiag.le
  have hFG_le : F (G (lfp F)) ≤ lfp F := (hF hGlfp_le).trans hFlfp.le
  have hFG_le_G : F (G (lfp F)) ≤ G (lfp F) := by
    have hinner : Monotone (fun y ↦ H (G (lfp F), y)) := fun _ _ h ↦ hH ⟨le_rfl, h⟩
    have hinnerG : Monotone (fun x ↦ H (x, lfp F)) := fun _ _ h ↦ hH ⟨h, le_rfl⟩
    calc
      F (G (lfp F)) = H (G (lfp F), F (G (lfp F))) := (apply_gfp hinner).symm
      _ ≤ H (G (lfp F), lfp F) := hH ⟨le_rfl, hFG_le⟩
      _ = G (lfp F) := apply_lfp hinnerG
  exact le_gfp (lfp_le hFG_le_G)

/-- First Beki\v{c} inequality: for monotone $H, K : U \times U \to U$,
$\mu x.\, H(x, \nu y.\, K(y, x)) \le \mu x.\, H(x, \nu y.\, K(y, \mu z.\, H(z, y)))$. -/
theorem lfp_bekic_le {H K : U × U → U} (hH : Monotone H) (hK : Monotone K) :
    lfp (fun x ↦ H (x, gfp (fun y ↦ K (y, x)))) ≤
      lfp (fun x ↦ H (x, gfp (fun y ↦ K (y, lfp (fun z ↦ H (z, y)))))) := by
  let F : U → U := fun y ↦ lfp (fun x ↦ H (x, y))
  let G : U → U := fun x ↦ gfp (fun y ↦ K (y, x))
  have hF : Monotone F := fun _ _ h ↦ lfp_mono fun x ↦ hH ⟨le_rfl, h⟩
  have hG : Monotone G := fun _ _ h ↦ gfp_mono fun y ↦ hK ⟨le_rfl, h⟩
  have hHG : Monotone (fun p : U × U ↦ H (p.2, G p.1)) :=
    fun _ _ h ↦ hH ⟨h.2, hG h.1⟩
  have hKF : Monotone (fun p : U × U ↦ K (p.2, F p.1)) :=
    fun _ _ h ↦ hK ⟨h.2, hF h.1⟩
  calc
    lfp (fun x ↦ H (x, gfp (fun y ↦ K (y, x))))
        = lfp (fun x ↦ F (G x)) := lfp_diag hHG
    _ = F (lfp (fun x ↦ G (F x))) := lfp_comp hF hG
    _ ≤ F (gfp (fun x ↦ G (F x))) := hF (lfp_le_gfp (hG.comp hF))
    _ = F (gfp (fun y ↦ K (y, F y))) := by rw [← gfp_diag hKF]

/-- Second Beki\v{c} inequality (dual of `PaperLib.Order.lfp_bekic_le`): for monotone
$H, K : U \times U \to U$,
$\nu x.\, H(x, \mu y.\, K(y, \nu z.\, H(z, y))) \le \nu x.\, H(x, \mu y.\, K(y, x))$. -/
theorem gfp_bekic_ge {H K : U × U → U} (hH : Monotone H) (hK : Monotone K) :
    gfp (fun x ↦ H (x, lfp (fun y ↦ K (y, gfp (fun z ↦ H (z, y)))))) ≤
      gfp (fun x ↦ H (x, lfp (fun y ↦ K (y, x)))) :=
  lfp_bekic_le (monotone_dual_bin hH) (monotone_dual_bin hK)

/-- Strictness witness for `PaperLib.Order.lfp_le_gfp`: on `Bool`, $\mu x.\, x < \nu x.\, x$. -/
theorem lfp_id_lt_gfp_id_bool :
    lfp (fun x : Bool ↦ x) < gfp (fun x : Bool ↦ x) := by
  have hbot : lfp (fun x : Bool ↦ x) = false := le_antisymm (lfp_id_le false) bot_le
  have htop : gfp (fun x : Bool ↦ x) = true := le_antisymm le_top (le_gfp_id true)
  rw [hbot, htop]
  decide

/-- Strictness witness for `PaperLib.Order.lfp_gfp_le_gfp_lfp`: on `Bool × Bool`, the monotone
coordinate swap $H((x_1, x_2), (y_1, y_2)) = (y_2, x_1)$ satisfies
$\mu x.\, \nu y.\, H(x, y) < \nu y.\, \mu x.\, H(x, y)$. -/
theorem lfp_gfp_lt_gfp_lfp_prod_bool :
    let H : (Bool × Bool) × (Bool × Bool) → Bool × Bool := fun p ↦ (p.2.2, p.1.1)
    lfp (fun x ↦ gfp (fun y ↦ H (x, y))) < gfp (fun y ↦ lfp (fun x ↦ H (x, y))) := by
  intro H
  have hlhs : lfp (fun x ↦ gfp (fun y ↦ H (x, y))) = (false, false) := by
    refine le_antisymm (lfp_le ?_) bot_le
    refine gfp_le fun y hy ↦ ?_
    exact ⟨hy.1.trans hy.2, hy.2⟩
  have hrhs : gfp (fun y ↦ lfp (fun x ↦ H (x, y))) = (true, true) := by
    refine le_antisymm le_top (le_gfp ?_)
    refine le_lfp fun x hx ↦ ?_
    exact ⟨hx.1, hx.1.trans hx.2⟩
  rw [hlhs, hrhs]
  exact ⟨⟨by decide, by decide⟩, fun h ↦ Bool.noConfusion (h.1 rfl)⟩

/-- Strictness witness for `PaperLib.Order.lfp_bekic_le`: on `Bool`, $H(x, y) = y$ and
$K(y, x) = x$ yield a strict inequality. -/
theorem lfp_bekic_lt_bool :
    let H : Bool × Bool → Bool := fun p ↦ p.2
    let K : Bool × Bool → Bool := fun p ↦ p.2
    lfp (fun x ↦ H (x, gfp (fun y ↦ K (y, x)))) <
      lfp (fun x ↦ H (x, gfp (fun y ↦ K (y, lfp (fun z ↦ H (z, y)))))) := by
  intro H K
  have h1 : lfp (fun x ↦ H (x, gfp (fun y ↦ K (y, x)))) = false := by
    refine le_antisymm (lfp_le ?_) bot_le
    simp only [H, K, gfp_const, le_refl]
  have h2 : lfp (fun x ↦ H (x, gfp (fun y ↦ K (y, lfp (fun z ↦ H (z, y)))))) = true := by
    simp only [H, K, lfp_const]
    exact le_antisymm le_top (le_gfp_id true)
  rw [h1, h2]
  decide

end MixedInequalities

end PaperLib.Order
