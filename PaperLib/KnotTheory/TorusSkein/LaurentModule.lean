module

public import PaperLib.KnotTheory.TorusSkein.Algebra

/-!
# The Berest–Samuelson Laurent Module and Solid-Torus Action

This module formalizes the Berest–Samuelson Laurent module $M = \bigoplus_{k \in \mathbb{Z}} R \cdot
Y^k$ over a commutative ring $R$ at a unit $q \in R^\times$, the quantum torus operators $e_{u,v}$
and their composition law, the right action of the Frohman–Gelca torus skein algebra $K_q(T^2)$ on
$M$, the Berest–Samuelson Chebyshev embedding $\iota_{\mathrm{L}} : R[y] \to M$ and retraction
$\pi_{\mathrm{L}} : M \to R[y]$, and the induced solid-torus right $K_q(T^2)$-module structure on
$R[y]$.

## Main declarations

- `KnotTheory.LaurentSkeinModule`, `KnotTheory.basisY`, `KnotTheory.deltaY`,
  `KnotTheory.quantumTorusOp`, `KnotTheory.quantumTorusOp_comp`, `KnotTheory.quantumTorusEquiv`
- `KnotTheory.laurentCurveOp`, `KnotTheory.laurentRightAct`,
  `KnotTheory.instRightModuleTorusSkeinLaurent`,
  `KnotTheory.instSMulCommClassRightTorusSkeinLaurent`, `KnotTheory.op_longitude_smul_basisY`
- `KnotTheory.laurentEmbed`, `KnotTheory.laurentRetract`, `KnotTheory.laurentEmbed_chebyshev_S`,
  `KnotTheory.mem_span_chebyshev_S_nat`, `KnotTheory.laurentRetract_comp_laurentEmbed`,
  `KnotTheory.solidTorusAct`, `KnotTheory.laurentEmbed_solidTorusAct`,
  `KnotTheory.instRightModuleTorusSkeinPolynomial`,
  `KnotTheory.instSMulCommClassRightTorusSkeinPolynomial`
-/

@[expose] public section

open Polynomial

namespace KnotTheory

/-! ### The Berest–Samuelson Laurent Module and Solid-Torus Action -/

/-- The Berest–Samuelson Laurent module $M = \bigoplus_{k \in \mathbb{Z}} R \cdot Y^k$, modeled on
`ℤ →₀ R`. -/
abbrev LaurentSkeinModule (R : Type*) [Zero R] : Type _ := ℤ →₀ R

section LaurentModule
variable (R : Type*) [CommRing R]

/-- Standard basis element $Y^k \in M$ (`k : ℤ`) of `LaurentSkeinModule R`. -/
noncomputable def basisY (k : ℤ) : LaurentSkeinModule R := Finsupp.single k (1 : R)

/-- Definitional formula for the standard basis vector `basisY R k`. -/
theorem basisY_def (k : ℤ) : basisY R k = Finsupp.single k (1 : R) := rfl

/-- Empty-link vector $\delta = Y - Y^{-1} \in M$ in `LaurentSkeinModule R`. -/
noncomputable def deltaY : LaurentSkeinModule R := basisY R 1 - basisY R (-1)

/-- Definitional formula for the empty-link vector `deltaY R = Y - Y⁻¹`. -/
theorem deltaY_def : deltaY R = basisY R 1 - basisY R (-1) := rfl

variable (q : Rˣ)

/-- The quantum torus operator $e_{u, v} \in \mathrm{End}_R(M)$ sending
$Y^k \mapsto (-1)^u q^{-u(v + 2k)} Y^{k+v}$. -/
noncomputable def quantumTorusOp (u v : ℤ) : LaurentSkeinModule R →ₗ[R] LaurentSkeinModule R :=
  Finsupp.linearCombination R fun k : ℤ ↦
    ((-1 : Rˣ) ^ u * q ^ (-u * (v + 2 * k))) • basisY R (k + v)

/-- Definitional formula for the quantum torus operator `quantumTorusOp`. -/
theorem quantumTorusOp_def (u v : ℤ) :
    quantumTorusOp R q u v =
      Finsupp.linearCombination R fun k : ℤ ↦
        ((-1 : Rˣ) ^ u * q ^ (-u * (v + 2 * k))) • basisY R (k + v) := rfl

/-- Action of `quantumTorusOp R q u v` on a basis element `basisY R k`. -/
@[simp, grind =]
theorem quantumTorusOp_basisY (u v k : ℤ) :
    quantumTorusOp R q u v (basisY R k) =
      ((-1 : Rˣ) ^ u * q ^ (-u * (v + 2 * k))) • basisY R (k + v) := by
  simp [quantumTorusOp, basisY]

/-- At `(0, 0)`, `quantumTorusOp` is the identity `R`-linear map. -/
@[simp, grind =]
theorem quantumTorusOp_zero_zero : quantumTorusOp R q 0 0 = LinearMap.id := by
  refine Finsupp.lhom_ext' fun k ↦ LinearMap.ext_ring ?_
  change quantumTorusOp R q 0 0 (basisY R k) = basisY R k; simp

/-- Quantum torus composition relation:
$e_{u,v} \circ e_{r,s} = q^{r v - u s} e_{r+u, s+v}$ on `LaurentSkeinModule R`. -/
@[simp, grind =]
theorem quantumTorusOp_comp (u v r s : ℤ) :
    quantumTorusOp R q u v ∘ₗ quantumTorusOp R q r s =
      (q ^ (r * v - u * s) : Rˣ) • quantumTorusOp R q (r + u) (s + v) := by
  refine Finsupp.lhom_ext' fun k ↦ LinearMap.ext_ring ?_
  change quantumTorusOp R q u v (quantumTorusOp R q r s (basisY R k)) =
    ((q ^ (r * v - u * s) : Rˣ) • quantumTorusOp R q (r + u) (s + v)) (basisY R k)
  rw [quantumTorusOp_basisY, Units.smul_def, map_smul, ← Units.smul_def, quantumTorusOp_basisY,
    LinearMap.smul_apply, quantumTorusOp_basisY, smul_smul, smul_smul]
  have h1 : ((-1 : Rˣ) ^ r * q ^ (-r * (s + 2 * k)) : Rˣ) *
      ((-1 : Rˣ) ^ u * q ^ (-u * (v + 2 * (k + s)))) =
      q ^ (r * v - u * s) * ((-1 : Rˣ) ^ (r + u) * q ^ (-(r + u) * (s + v + 2 * k))) := by
    calc ((-1 : Rˣ) ^ r * q ^ (-r * (s + 2 * k)) : Rˣ) *
          ((-1 : Rˣ) ^ u * q ^ (-u * (v + 2 * (k + s))))
        = ((-1 : Rˣ) ^ r * (-1 : Rˣ) ^ u) *
            (q ^ (-r * (s + 2 * k)) * q ^ (-u * (v + 2 * (k + s)))) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = (-1 : Rˣ) ^ (r + u) * (q ^ (r * v - u * s) * q ^ (-(r + u) * (s + v + 2 * k))) := by
          rw [← zpow_add, ← zpow_add, ← zpow_add]; congr 2; ring
      _ = q ^ (r * v - u * s) * ((-1 : Rˣ) ^ (r + u) * q ^ (-(r + u) * (s + v + 2 * k))) := by
          simp only [mul_assoc, mul_comm]
  rw [h1, add_assoc k s v]

/-- Bundled invertible `R`-linear equivalence on `LaurentSkeinModule R` given by $e_{u,v}$ with
inverse $e_{-u,-v}$. -/
noncomputable def quantumTorusEquiv (u v : ℤ) : LaurentSkeinModule R ≃ₗ[R] LaurentSkeinModule R :=
  LinearEquiv.ofLinearMap (quantumTorusOp R q u v) (quantumTorusOp R q (-u) (-v))
    (by rw [quantumTorusOp_comp, show -u * v - u * -v = 0 by ring, neg_add_cancel, neg_add_cancel,
          zpow_zero, one_smul, quantumTorusOp_zero_zero])
    (by rw [quantumTorusOp_comp, show u * -v - -u * v = 0 by ring, add_neg_cancel, add_neg_cancel,
          zpow_zero, one_smul, quantumTorusOp_zero_zero])

@[simp, grind =] theorem quantumTorusEquiv_apply (u v : ℤ) (m : LaurentSkeinModule R) :
    quantumTorusEquiv R q u v m = quantumTorusOp R q u v m := rfl

@[simp, grind =] theorem quantumTorusEquiv_symm (u v : ℤ) :
    (quantumTorusEquiv R q u v).symm = quantumTorusEquiv R q (-u) (-v) := by ext m; rfl

/-- Symmetrized curve operator $e_{r,s} + e_{-r,-s}$ on `LaurentSkeinModule R`. -/
noncomputable def laurentCurveOp (r s : ℤ) : LaurentSkeinModule R →ₗ[R] LaurentSkeinModule R :=
  quantumTorusOp R q r s + quantumTorusOp R q (-r) (-s)

/-- Definitional formula for the symmetrized curve operator `laurentCurveOp`. -/
theorem laurentCurveOp_def (r s : ℤ) :
    laurentCurveOp R q r s = quantumTorusOp R q r s + quantumTorusOp R q (-r) (-s) := rfl

/-- Right-action `R`-linear representation map from `TorusSkein R q` into endomorphisms of
`LaurentSkeinModule R`, sending `1 ↦ id` and `(r, s)_T ↦ e_{r,s} + e_{-r,-s}`. -/
noncomputable def laurentRightAct :
    TorusSkein R q →ₗ[R] (LaurentSkeinModule R →ₗ[R] LaurentSkeinModule R) :=
  TorusSkein.liftLinear LinearMap.id (fun r s ↦ laurentCurveOp R q r s)
    (fun r s ↦ by simp [laurentCurveOp, add_comm]) (by simp [laurentCurveOp, two_smul])

@[simp, grind =] theorem laurentRightAct_emptyLink :
    laurentRightAct R q (TorusSkein.emptyLink R q) = LinearMap.id := by simp [laurentRightAct]

@[simp, grind =] theorem laurentRightAct_one : laurentRightAct R q 1 = LinearMap.id :=
  laurentRightAct_emptyLink R q

@[simp, grind =] theorem laurentRightAct_curve (r s : ℤ) :
    laurentRightAct R q (TorusSkein.curve R q r s) = laurentCurveOp R q r s := by
  simp [laurentRightAct]

/-- Right anti-multiplicativity
`laurentRightAct R q (a * b) = laurentRightAct R q b ∘ₗ laurentRightAct R q a`. -/
theorem laurentRightAct_mul (a b : TorusSkein R q) :
    laurentRightAct R q (a * b) = laurentRightAct R q b ∘ₗ laurentRightAct R q a := by
  let L : TorusSkein R q →ₗ[R] TorusSkein R q →ₗ[R]
      (LaurentSkeinModule R →ₗ[R] LaurentSkeinModule R) :=
    LinearMap.mk₂ R (fun x y ↦ laurentRightAct R q (TorusSkein.mulBilin R q x y))
      (fun x₁ x₂ y ↦ by simp [map_add]) (fun c x y ↦ by simp [map_smul])
      (fun x y₁ y₂ ↦ by simp [map_add]) (fun c x y ↦ by simp [map_smul])
  let Rmap : TorusSkein R q →ₗ[R] TorusSkein R q →ₗ[R]
      (LaurentSkeinModule R →ₗ[R] LaurentSkeinModule R) :=
    LinearMap.mk₂ R (fun x y ↦ laurentRightAct R q y ∘ₗ laurentRightAct R q x)
      (fun x₁ x₂ y ↦ by ext m; simp [map_add]) (fun c x y ↦ by ext m; simp [map_smul])
      (fun x y₁ y₂ ↦ by ext m; simp [map_add]) (fun c x y ↦ by ext m; simp [map_smul])
  have hLR : L = Rmap := by
    refine TorusSkein.linearMap_ext
      (TorusSkein.linearMap_ext (by simp [L, Rmap]) fun _ _ ↦ by simp [L, Rmap])
      fun r s ↦ TorusSkein.linearMap_ext (by simp [L, Rmap]) fun u v ↦ ?_
    change laurentRightAct R q
        (TorusSkein.mulBilin R q (TorusSkein.curve R q r s) (TorusSkein.curve R q u v)) =
      laurentRightAct R q (TorusSkein.curve R q u v) ∘ₗ
        laurentRightAct R q (TorusSkein.curve R q r s)
    rw [TorusSkein.mulBilin_curve, map_add, Units.smul_def, Units.smul_def, map_smul, map_smul,
      ← Units.smul_def, ← Units.smul_def, laurentRightAct_curve, laurentRightAct_curve,
      laurentRightAct_curve, laurentRightAct_curve, laurentCurveOp, laurentCurveOp,
      laurentCurveOp, laurentCurveOp, smul_add, smul_add, LinearMap.add_comp, LinearMap.comp_add,
      LinearMap.comp_add, quantumTorusOp_comp, quantumTorusOp_comp, quantumTorusOp_comp,
      quantumTorusOp_comp]
    rw [show -r * v - u * -s = -(r * v - u * s) by ring,
      show r * -v - -u * s = -(r * v - u * s) by ring,
      show -r * -v - -u * -s = r * v - u * s by ring,
      show quantumTorusOp R q (-r + -u) (-s + -v) =
        quantumTorusOp R q (-(r + u)) (-(s + v)) by congr 1 <;> ring,
      show quantumTorusOp R q (r + -u) (s + -v) =
        quantumTorusOp R q (r - u) (s - v) by rw [← sub_eq_add_neg, ← sub_eq_add_neg],
      show quantumTorusOp R q (-r + u) (-s + v) =
        quantumTorusOp R q (-(r - u)) (-(s - v)) by
        rw [show -r + u = -(r - u) by ring, show -s + v = -(s - v) by ring]]
    abel
  exact DFunLike.congr_fun (DFunLike.congr_fun hLR a) b

/-- Right `TorusSkein R q`-module structure on `LaurentSkeinModule R`. -/
noncomputable instance instRightModuleTorusSkeinLaurent :
    Module (TorusSkein R q)ᵐᵒᵖ (LaurentSkeinModule R) where
  smul a m := laurentRightAct R q (MulOpposite.unop a) m
  one_smul m := by change laurentRightAct R q 1 m = m; simp
  mul_smul a b m := by
    change laurentRightAct R q (MulOpposite.unop b * MulOpposite.unop a) m =
      laurentRightAct R q (MulOpposite.unop a) (laurentRightAct R q (MulOpposite.unop b) m)
    rw [laurentRightAct_mul, LinearMap.comp_apply]
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  add_smul a b m := by
    change laurentRightAct R q (MulOpposite.unop a + MulOpposite.unop b) m =
      laurentRightAct R q (MulOpposite.unop a) m + laurentRightAct R q (MulOpposite.unop b) m
    rw [map_add, LinearMap.add_apply]
  zero_smul m := by change laurentRightAct R q 0 m = 0; rw [map_zero, LinearMap.zero_apply]

/-- Definitional formula for the right `TorusSkein R q`-action on `LaurentSkeinModule R`. -/
theorem op_smul_laurent_def (a : TorusSkein R q) (m : LaurentSkeinModule R) :
    MulOpposite.op a • m = laurentRightAct R q a m := rfl

@[simp, grind =]
theorem op_curve_smul_laurent (r s : ℤ) (m : LaurentSkeinModule R) :
    MulOpposite.op (TorusSkein.curve R q r s) • m =
      quantumTorusOp R q r s m + quantumTorusOp R q (-r) (-s) m := by
  rw [op_smul_laurent_def, laurentRightAct_curve, laurentCurveOp_def, LinearMap.add_apply]

/-- Compatibility between `R`-scalar multiplication and the right `TorusSkein R q`-action on
`LaurentSkeinModule R`. -/
instance instSMulCommClassRightTorusSkeinLaurent :
    SMulCommClass R (TorusSkein R q)ᵐᵒᵖ (LaurentSkeinModule R) where
  smul_comm c a m := (map_smul (laurentRightAct R q (MulOpposite.unop a)) c m).symm

/-- Action of the longitude $y = (0, 1)_T$ on $Y^k \in M$: $Y^k \cdot y = Y^{k+1} + Y^{k-1}$. -/
@[simp, grind =]
theorem op_longitude_smul_basisY (k : ℤ) :
    MulOpposite.op (TorusSkein.longitude R q) • basisY R k =
      basisY R (k + 1) + basisY R (k - 1) := by
  rw [TorusSkein.longitude_def, op_curve_smul_laurent, quantumTorusOp_basisY,
    quantumTorusOp_basisY]
  simp [sub_eq_add_neg]

/-- Berest–Samuelson `R`-linear embedding $\iota_{\mathrm{L}} : R[y] \to M$ sending
$p(y) \mapsto \delta \cdot p(y)$. -/
noncomputable def laurentEmbed : Polynomial R →ₗ[R] LaurentSkeinModule R :=
  (laurentRightAct R q).flip (deltaY R) ∘ₗ (Polynomial.aeval (TorusSkein.longitude R q)).toLinearMap

/-- Definitional formula for the Berest–Samuelson embedding `laurentEmbed`. -/
theorem laurentEmbed_def (p : Polynomial R) :
    laurentEmbed R q p =
      MulOpposite.op (Polynomial.aeval (TorusSkein.longitude R q) p) • deltaY R := rfl

@[simp, grind =] theorem laurentEmbed_one : laurentEmbed R q 1 = deltaY R := by
  rw [laurentEmbed_def, map_one, MulOpposite.op_one, one_smul]

/-- Berest–Samuelson `R`-linear retraction $\pi_{\mathrm{L}} : M \to R[y]$ sending
$Y^k \mapsto S_{k-1}(y)$ for $k > 0$ and $Y^k \mapsto 0$ for $k \le 0$. -/
noncomputable def laurentRetract : LaurentSkeinModule R →ₗ[R] Polynomial R :=
  Finsupp.linearCombination R fun k : ℤ ↦ if 0 < k then Polynomial.Chebyshev.S R (k - 1) else 0

/-- Definitional formula for the Berest–Samuelson retraction `laurentRetract`. -/
theorem laurentRetract_def :
    laurentRetract R = Finsupp.linearCombination R fun k : ℤ ↦
      if 0 < k then Polynomial.Chebyshev.S R (k - 1) else 0 := rfl

@[simp, grind =] theorem laurentRetract_basisY (k : ℤ) :
    laurentRetract R (basisY R k) = if 0 < k then Polynomial.Chebyshev.S R (k - 1) else 0 := by
  simp [laurentRetract, basisY]

/-- On every odd basis difference $Y^k - Y^{-k}$, `laurentRetract R` recovers $S_{k-1}$ for all
`k : ℤ`. -/
@[simp, grind =]
theorem laurentRetract_sub_basisY (k : ℤ) :
    laurentRetract R (basisY R k - basisY R (-k)) = Polynomial.Chebyshev.S R (k - 1) := by
  rw [map_sub, laurentRetract_basisY, laurentRetract_basisY]
  rcases lt_trichotomy 0 k with hk | rfl | hk
  · split_ifs with h1 h2 <;> first | exact sub_zero _ | omega
  · simp
  · split_ifs with h1 h2
    · omega
    · omega
    · rw [zero_sub]; linear_combination -(Polynomial.Chebyshev.S_neg_sub_one R k)
    · omega

@[simp, grind =] theorem laurentRetract_deltaY : laurentRetract R (deltaY R) = 1 := by
  rw [deltaY_def, laurentRetract_sub_basisY, sub_self, Polynomial.Chebyshev.S_zero]

/-- Chebyshev image formula under the Berest–Samuelson embedding:
$\iota_{\mathrm{L}}(S_d(y)) = Y^{d+1} - Y^{-(d+1)}$ for all $d \in \mathbb{Z}$. -/
@[simp, grind =]
theorem laurentEmbed_chebyshev_S (d : ℤ) :
    laurentEmbed R q (Polynomial.Chebyshev.S R d) = basisY R (d + 1) - basisY R (-(d + 1)) := by
  induction d using Polynomial.Chebyshev.induct with
  | zero => simp [deltaY_def]
  | one =>
    rw [Polynomial.Chebyshev.S_one, laurentEmbed_def, Polynomial.aeval_X, deltaY_def, smul_sub,
      op_longitude_smul_basisY, op_longitude_smul_basisY]
    norm_num; abel
  | add_two k ih1 ih0 =>
    rw [Polynomial.Chebyshev.S_add_two, mul_comm X, map_sub, laurentEmbed_def, map_mul,
      Polynomial.aeval_X, MulOpposite.op_mul, mul_smul, ← laurentEmbed_def, ih1, ih0, smul_sub,
      op_longitude_smul_basisY, op_longitude_smul_basisY]
    rw [show (k : ℤ) + 1 + 1 + 1 = (k : ℤ) + 2 + 1 by ring,
      show (k : ℤ) + 1 + 1 - 1 = (k : ℤ) + 1 by ring,
      show -((k : ℤ) + 1 + 1) + 1 = -((k : ℤ) + 1) by ring,
      show -((k : ℤ) + 1 + 1) - 1 = -((k : ℤ) + 2 + 1) by ring]
    abel
  | neg_add_one k ih0 ih1 =>
    rw [Polynomial.Chebyshev.S_sub_one, mul_comm X, map_sub, laurentEmbed_def, map_mul,
      Polynomial.aeval_X, MulOpposite.op_mul, mul_smul, ← laurentEmbed_def, ih0, ih1, smul_sub,
      op_longitude_smul_basisY, op_longitude_smul_basisY]
    have h4 : -(-(k : ℤ) + 1) - 1 = -(-(k : ℤ) + 1 + 1) := by ring
    have hb1 : basisY R (-(k : ℤ) + 1 - 1) = basisY R (-(k : ℤ) - 1 + 1) := by congr 1; ring
    have hb2 : basisY R (-(-(k : ℤ) + 1) + 1) = basisY R (-(-(k : ℤ) - 1 + 1)) := by congr 1; ring
    rw [hb1, hb2, h4]; abel

/-- Every polynomial in `R[X]` lies in the `R`-linear span of `{S_d}_{d : ℕ}`. -/
theorem mem_span_chebyshev_S_nat (p : Polynomial R) :
    p ∈ Submodule.span R (Set.range fun d : ℕ ↦ Polynomial.Chebyshev.S R d) := by
  let W := Submodule.span R (Set.range fun d : ℕ ↦ Polynomial.Chebyshev.S R d)
  have hmulX (f : Polynomial R) (hf : f ∈ W) : X * f ∈ W := by
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact zero_mem W)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
      (fun c a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem W c ha) hf
    rintro _ ⟨_ | k, rfl⟩
    · change X * Polynomial.Chebyshev.S R (0 : ℕ) ∈ W
      rw [Nat.cast_zero, Polynomial.Chebyshev.S_zero, mul_one, ← Polynomial.Chebyshev.S_one R]
      exact Submodule.subset_span ⟨1, rfl⟩
    · change X * Polynomial.Chebyshev.S R (k + 1 : ℕ) ∈ W
      have hrec : X * Polynomial.Chebyshev.S R (k + 1 : ℕ) =
          Polynomial.Chebyshev.S R (k + 2 : ℕ) + Polynomial.Chebyshev.S R (k : ℕ) := by
        push_cast; linear_combination -Polynomial.Chebyshev.S_add_two R k
      rw [hrec]
      exact add_mem (Submodule.subset_span ⟨k + 2, rfl⟩) (Submodule.subset_span ⟨k, rfl⟩)
  have hXpow (n : ℕ) : X ^ n ∈ W := by
    induction n with
    | zero => rw [pow_zero, ← Polynomial.Chebyshev.S_zero R]; exact Submodule.subset_span ⟨0, rfl⟩
    | succ n ih => rw [pow_succ']; exact hmulX (X ^ n) ih
  induction p using Polynomial.induction_on' with
  | add f g hf hg => exact add_mem hf hg
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul]
    exact Submodule.smul_mem W c (hXpow n)

/-- Retraction identity $\pi_{\mathrm{L}} \circ \iota_{\mathrm{L}} = \mathrm{id}_{R[y]}$. -/
@[simp, grind =]
theorem laurentRetract_comp_laurentEmbed :
    laurentRetract R ∘ₗ laurentEmbed R q = LinearMap.id := by
  refine LinearMap.ext fun p ↦ ?_
  change laurentRetract R (laurentEmbed R q p) = p
  refine Submodule.span_induction (by rintro _ ⟨d, rfl⟩; simp) (by simp)
    (fun f g _ _ hf hg ↦ by rw [map_add, map_add, hf, hg])
    (fun c f _ hf ↦ by rw [map_smul, map_smul, hf]) (mem_span_chebyshev_S_nat R p)

@[simp, grind =] theorem laurentRetract_laurentEmbed (p : Polynomial R) :
    laurentRetract R (laurentEmbed R q p) = p :=
  DFunLike.congr_fun (laurentRetract_comp_laurentEmbed R q) p

/-- Solid-torus right action of `a : TorusSkein R q` on `p : Polynomial R`:
$p \cdot a = \pi_{\mathrm{L}}(\iota_{\mathrm{L}}(p) \cdot a)$. -/
noncomputable def solidTorusAct (p : Polynomial R) (a : TorusSkein R q) : Polynomial R :=
  laurentRetract R (MulOpposite.op a • laurentEmbed R q p)

/-- Definitional formula for the solid-torus right action `solidTorusAct`. -/
theorem solidTorusAct_def (p : Polynomial R) (a : TorusSkein R q) :
    solidTorusAct R q p a = laurentRetract R (MulOpposite.op a • laurentEmbed R q p) := rfl

@[simp, grind =] theorem solidTorusAct_one (p : Polynomial R) : solidTorusAct R q p 1 = p := by
  rw [solidTorusAct_def, MulOpposite.op_one, one_smul, laurentRetract_laurentEmbed]

private theorem laurentEmbed_laurentRetract_sub_basisY (k : ℤ) :
    laurentEmbed R q (laurentRetract R (basisY R k - basisY R (-k))) =
      basisY R k - basisY R (-k) := by
  rw [laurentRetract_sub_basisY, laurentEmbed_chebyshev_S, sub_add_cancel]

/-- Equivariance of the Berest–Samuelson embedding:
$\iota_{\mathrm{L}}(p \cdot a) = \iota_{\mathrm{L}}(p) \cdot a$ for all $p \in R[y]$ and
$a \in K_q(T^2)$. -/
@[simp, grind =]
theorem laurentEmbed_solidTorusAct (p : Polynomial R) (a : TorusSkein R q) :
    laurentEmbed R q (solidTorusAct R q p a) = MulOpposite.op a • laurentEmbed R q p := by
  let L : TorusSkein R q →ₗ[R] LaurentSkeinModule R :=
    (laurentEmbed R q ∘ₗ laurentRetract R) ∘ₗ (laurentRightAct R q).flip (laurentEmbed R q p)
  let Rmap : TorusSkein R q →ₗ[R] LaurentSkeinModule R :=
    (laurentRightAct R q).flip (laurentEmbed R q p)
  suffices hLR : L = Rmap from DFunLike.congr_fun hLR a
  refine TorusSkein.linearMap_ext (by simp [L, Rmap]) fun r s ↦ ?_
  change laurentEmbed R q
      (laurentRetract R (MulOpposite.op (TorusSkein.curve R q r s) • laurentEmbed R q p)) =
    MulOpposite.op (TorusSkein.curve R q r s) • laurentEmbed R q p
  refine Submodule.span_induction ?_ (by simp)
    (fun f g _ _ hf hg ↦ by simp only [map_add, smul_add, hf, hg])
    (fun c f _ hf ↦ by
      rw [map_smul (laurentEmbed R q), ← smul_comm c (MulOpposite.op (TorusSkein.curve R q r s)),
        map_smul (laurentRetract R), map_smul (laurentEmbed R q), hf])
    (mem_span_chebyshev_S_nat R p)
  rintro _ ⟨d, rfl⟩
  set k : ℤ := (d : ℤ) + 1
  change laurentEmbed R q (laurentRetract R (MulOpposite.op (TorusSkein.curve R q r s) •
      laurentEmbed R q (Polynomial.Chebyshev.S R d))) =
    MulOpposite.op (TorusSkein.curve R q r s) • laurentEmbed R q (Polynomial.Chebyshev.S R d)
  rw [laurentEmbed_chebyshev_S]
  have hact : MulOpposite.op (TorusSkein.curve R q r s) • (basisY R k - basisY R (-k)) =
      ((-1 : Rˣ) ^ r * q ^ (-r * (s + 2 * k))) • (basisY R (k + s) - basisY R (-(k + s))) +
        ((-1 : Rˣ) ^ r * q ^ (r * (-s + 2 * k))) • (basisY R (k - s) - basisY R (-(k - s))) := by
    rw [smul_sub, op_curve_smul_laurent, op_curve_smul_laurent, quantumTorusOp_basisY,
      quantumTorusOp_basisY, quantumTorusOp_basisY, quantumTorusOp_basisY]
    have hsign : ((-1 : Rˣ) ^ (-r) : Rˣ) = (-1 : Rˣ) ^ r := by
      rw [zpow_neg, ← inv_zpow, show (-1 : Rˣ)⁻¹ = -1 by ext; simp]
    rw [hsign, show -(-r) * (-s + 2 * -k) = -r * (s + 2 * k) by ring,
      show -(-r) * (-s + 2 * k) = r * (-s + 2 * k) by ring,
      show -r * (s + 2 * -k) = r * (-s + 2 * k) by ring,
      show -k + -s = -(k + s) by ring, show k + -s = k - s by ring,
      show -k + s = -(k - s) by ring, smul_sub, smul_sub]
    abel
  change laurentEmbed R q (laurentRetract R
      (MulOpposite.op (TorusSkein.curve R q r s) • (basisY R k - basisY R (-k)))) =
    MulOpposite.op (TorusSkein.curve R q r s) • (basisY R k - basisY R (-k))
  rw [hact, map_add, Units.smul_def, Units.smul_def, map_smul, map_smul, map_add, map_smul,
    map_smul, laurentEmbed_laurentRetract_sub_basisY, laurentEmbed_laurentRetract_sub_basisY,
    ← Units.smul_def, ← Units.smul_def]

@[simp, grind =] theorem solidTorusAct_mul (p : Polynomial R) (a b : TorusSkein R q) :
    solidTorusAct R q p (a * b) = solidTorusAct R q (solidTorusAct R q p a) b := by
  rw [solidTorusAct_def, solidTorusAct_def, laurentEmbed_solidTorusAct, ← mul_smul,
    ← MulOpposite.op_mul]

/-- Induced right `TorusSkein R q`-module structure on the solid-torus skein module `Polynomial R`
at unit parameter `q : Rˣ`. -/
noncomputable instance instRightModuleTorusSkeinPolynomial :
    Module (TorusSkein R q)ᵐᵒᵖ (Polynomial R) where
  smul a p := solidTorusAct R q p (MulOpposite.unop a)
  one_smul p := solidTorusAct_one R q p
  mul_smul a b p := solidTorusAct_mul R q p (MulOpposite.unop b) (MulOpposite.unop a)
  smul_zero a := by
    change solidTorusAct R q 0 (MulOpposite.unop a) = 0; simp [solidTorusAct]
  smul_add a f g := by
    change solidTorusAct R q (f + g) (MulOpposite.unop a) =
      solidTorusAct R q f (MulOpposite.unop a) + solidTorusAct R q g (MulOpposite.unop a)
    simp [solidTorusAct, map_add, smul_add]
  add_smul a b p := by
    change solidTorusAct R q p (MulOpposite.unop a + MulOpposite.unop b) =
      solidTorusAct R q p (MulOpposite.unop a) + solidTorusAct R q p (MulOpposite.unop b)
    simp [solidTorusAct, MulOpposite.op_add, add_smul, map_add]
  zero_smul p := by change solidTorusAct R q p 0 = 0; simp [solidTorusAct]

/-- Definitional formula for the right `TorusSkein R q`-action on `Polynomial R`. -/
theorem op_smul_polynomial_def (a : TorusSkein R q) (p : Polynomial R) :
    MulOpposite.op a • p = solidTorusAct R q p a := rfl

/-- Compatibility between `R`-scalar multiplication and the right `TorusSkein R q`-action on
`Polynomial R`. -/
instance instSMulCommClassRightTorusSkeinPolynomial :
    SMulCommClass R (TorusSkein R q)ᵐᵒᵖ (Polynomial R) where
  smul_comm c a p := by
    change c • solidTorusAct R q p (MulOpposite.unop a) =
      solidTorusAct R q (c • p) (MulOpposite.unop a)
    rw [solidTorusAct_def, solidTorusAct_def, map_smul (laurentEmbed R q),
      ← smul_comm c (MulOpposite.op (MulOpposite.unop a)), map_smul (laurentRetract R)]

@[simp, grind =] theorem solidTorusAct_one_aeval_longitude (p : Polynomial R) :
    solidTorusAct R q 1 (Polynomial.aeval (TorusSkein.longitude R q) p) = p := by
  rw [solidTorusAct_def, laurentEmbed_one, ← laurentEmbed_def, laurentRetract_laurentEmbed]

end LaurentModule

end KnotTheory
