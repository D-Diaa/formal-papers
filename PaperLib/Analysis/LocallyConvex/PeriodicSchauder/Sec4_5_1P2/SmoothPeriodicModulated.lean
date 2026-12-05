/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P2.ExpSchwartzModulated

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Group.Integral

/-!
# Smooth $\gamma$-Periodic Space $\mathcal{S}(G/\gamma^{\mathbb{Z}})$ and Its Isotypic Fibers

Develops the smooth $\gamma$-periodic locally convex space $\mathcal{S}(G/\gamma^{\mathbb{Z}})$
and the $\chi|_{G_1}$-homogeneous subspace $\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$ on an
$\mathbb{R}_{>0}$-modulated locally compact abelian group $(G, |\cdot|_G, \tau)$ with
$\gamma \in G$ satisfying $\log|\gamma|_G \neq 0$:

1. **Smooth $\gamma$-periodic functions $\mathcal{S}(G/\gamma^{\mathbb{Z}})$
   (`SmoothPeriodicModulated M γ`)**:
   $\gamma$-periodic functions on $G$ whose slices $u \mapsto f(k \cdot \tau(e^u))$ are $C^\infty$
   with jointly continuous derivatives on $G_1 \times \mathbb{R}$, equipped with the $C^n$
   seminorms `SmoothPeriodicModulated.ckSeminorm` when $\log|\gamma|_G \neq 0$.
2. **Isotypic subspace $\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$ and identification with
   $C^\infty(\mathbb{R}/|\log|\gamma|_G|\mathbb{Z})$**:
   - `SmoothPeriodicModulated.isotypicSubspace`: the closed $\chi|_{G_1}$-homogeneous subspace
     $\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$.
   - `SmoothPeriodicModulated.fiberCharElem`: the canonical inclusion of the character fiber
     $(\gamma^{\mathbb{Z}})^\perp_\chi$ into $\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$.
   - `SmoothPeriodicModulated.isotypicEquivPeriodic`: topological linear isomorphism
     $\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}}) \simeq_L
     C^\infty(\mathbb{R}/|\log|\gamma|_G|\mathbb{Z})$ sending `fiberCharElem M hγ χ m` to
     `SmoothPeriodic.fourierMode |M.logNorm γ| (signIndex M γ m)` (handling both signs of
     $\log|\gamma|_G$).

## Main declarations

- `PeriodicSchauder.Monogenic.SmoothPeriodicModulated`,
  `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.derivSeminorm`,
  `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.ckSeminorm`,
  `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.withSeminorms_ck`,
  `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.ofAnnihilatorChar`
- `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.isotypicSubspace`,
  `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.isClosed_isotypicSubspace`,
  `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.fiberCharElem`,
  `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.twistRate`,
  `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.signIndex`,
  `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.isotypicEquivPeriodic`,
  `PeriodicSchauder.Monogenic.SmoothPeriodicModulated.isotypicEquivPeriodic_fiberCharElem`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ContDiff NNReal

namespace PeriodicSchauder.Monogenic

open PaperLib.PeriodicSchauder

/-! ### 1. Smooth $\gamma$-periodic functions $\mathcal{S}(G/\gamma^{\mathbb{Z}})$ -/

section SmoothPeriodicModulatedSpace

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- The Fréchet space $\mathcal{S}(G / \gamma^{\mathbb{Z}})$ of smooth $\gamma$-periodic
complex-valued functions on an $\mathbb{R}_{>0}$-modulated LCA group $G$. -/
@[ext]
structure SmoothPeriodicModulated (M : ModulatedLCA G) (γ : G) where
  /-- The underlying $\gamma$-periodic function `G → ℂ`. -/
  toFun : G → ℂ
  /-- Smoothness along every `G₁`-slice `u ↦ toFun (k * τ(exp u))`. -/
  smoothSlice' : ∀ k : M.normOne, ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ toFun ((k : G) * M.expSection u))
  /-- Joint continuity of every `u`-derivative on `G₁ × ℝ`. -/
  continuous_iteratedDerivSlice' : ∀ n : ℕ, Continuous (fun p : M.normOne × ℝ ↦
    iteratedDeriv n (fun u : ℝ ↦ toFun ((p.1 : G) * M.expSection u)) p.2)
  /-- $\gamma$-periodicity: `toFun (γ * g) = toFun g`. -/
  periodic' : ∀ g : G, toFun (γ * g) = toFun g

namespace SmoothPeriodicModulated

variable {M : ModulatedLCA G} {γ : G}

instance : FunLike (SmoothPeriodicModulated M γ) G ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem coe_mk (f : G → ℂ)
    (hs : ∀ k : M.normOne, ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ f ((k : G) * M.expSection u)))
    (hc : ∀ n : ℕ, Continuous (fun p : M.normOne × ℝ ↦
      iteratedDeriv n (fun u : ℝ ↦ f ((p.1 : G) * M.expSection u)) p.2))
    (hp : ∀ g : G, f (γ * g) = f g) :
    ⇑(mk f hs hc hp) = f := rfl

theorem periodic (f : SmoothPeriodicModulated M γ) (g : G) : f (γ * g) = f g := f.periodic' g

theorem periodic_zpow (f : SmoothPeriodicModulated M γ) (n : ℤ) (g : G) :
    f (γ ^ n * g) = f g := by
  induction n using Int.induction_on generalizing g with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, mul_comm (γ ^ (n : ℤ)) γ, mul_assoc, f.periodic, ih]
  | pred n ih =>
    have hinv : ∀ h : G, f (γ⁻¹ * h) = f h := fun h ↦ by
      have h1 := f.periodic (γ⁻¹ * h)
      rw [mul_inv_cancel_left] at h1
      exact h1.symm
    rw [zpow_sub_one, mul_comm (γ ^ (-n : ℤ)) γ⁻¹, mul_assoc, hinv, ih]

@[fun_prop]
theorem continuous (f : SmoothPeriodicModulated M γ) : Continuous f := by
  have h0 : Continuous (fun p : M.normOne × ℝ ↦ f ((p.1 : G) * M.expSection p.2)) := by
    have hc := f.continuous_iteratedDerivSlice' 0
    have heq : (fun p : M.normOne × ℝ ↦
        iteratedDeriv 0 (fun u : ℝ ↦ f.toFun ((p.1 : G) * M.expSection u)) p.2) =
        fun p : M.normOne × ℝ ↦ f ((p.1 : G) * M.expSection p.2) := by
      ext p
      exact congr_fun (iteratedDeriv_zero (𝕜 := ℝ)
        (f := fun u : ℝ ↦ f.toFun ((p.1 : G) * M.expSection u))) p.2
    rwa [heq] at hc
  have hcomp : (⇑f : G → ℂ) =
      (fun p : M.normOne × ℝ ↦ f ((p.1 : G) * M.expSection p.2)) ∘ M.prodRealEquiv := by
    ext g
    simp only [Function.comp_apply, ModulatedLCA.prodRealEquiv_apply]
    exact congr_arg f (M.eq_projNormOne_mul_expSection g)
  rw [hcomp]
  exact h0.comp M.prodRealEquiv.continuous

/-- Every `n`-th `u`-derivative of a $\gamma$-periodic function is bounded on `G₁ × ℝ` whenever
`M.logNorm γ ≠ 0`. -/
theorem bddAbove_norm_iteratedDeriv (hγ : M.logNorm γ ≠ 0) (f : SmoothPeriodicModulated M γ)
    (n : ℕ) :
    BddAbove (Set.range fun p : M.normOne × ℝ ↦
      ‖iteratedDeriv n (fun u : ℝ ↦ f ((p.1 : G) * M.expSection u)) p.2‖) := by
  set L : ℝ := |M.logNorm γ|
  have hcomp : IsCompact ((Set.univ : Set M.normOne) ×ˢ Set.Icc (0 : ℝ) L) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨C, hC⟩ := (hcomp.image (f.continuous_iteratedDerivSlice' n).norm).bddAbove
  refine ⟨C, ?_⟩
  rintro _ ⟨⟨k, u⟩, rfl⟩
  have hshift_eq : ∀ (q : ℤ),
      iteratedDeriv n (fun w : ℝ ↦ f ((k : G) * M.expSection w)) u =
        iteratedDeriv n
          (fun w : ℝ ↦ f (((M.projNormOne (γ ^ (-q)) * k : M.normOne) : G) * M.expSection w))
          (u - (q : ℝ) * M.logNorm γ) := fun q ↦ by
    have hfun : (fun w : ℝ ↦ f ((k : G) * M.expSection w)) =
        fun w : ℝ ↦
          (fun v : ℝ ↦ f (((M.projNormOne (γ ^ (-q)) * k : M.normOne) : G) * M.expSection v))
            (w + (-(q : ℝ) * M.logNorm γ)) := by
      ext w
      rw [← f.periodic_zpow (-q) ((k : G) * M.expSection w)]
      congr 1
      have hgq : γ ^ (-q) = (M.projNormOne (γ ^ (-q)) : G) *
          M.expSection (M.logNorm (γ ^ (-q))) :=
        M.eq_projNormOne_mul_expSection _
      conv_lhs => rw [hgq]
      rw [M.logNorm_zpow, Int.cast_neg, neg_mul, Subgroup.coe_mul, M.expSection_add]
      ac_rfl
    rw [hfun]
    simpa [sub_eq_add_neg, add_assoc] using
      PeriodicSchauder.Monogenic.iteratedDeriv_comp_add_right n
        (fun v : ℝ ↦ f (((M.projNormOne (γ ^ (-q)) * k : M.normOne) : G) * M.expSection v))
        (-(q : ℝ) * M.logNorm γ) u
  rcases lt_or_gt_of_ne hγ with hneg | hpos
  · have hL_eq : L = -M.logNorm γ := abs_of_neg hneg
    set q' : ℤ := ⌈u / M.logNorm γ⌉
    have hmem : u - (q' : ℝ) * M.logNorm γ ∈ Set.Icc (0 : ℝ) L := by
      have h1 : u / M.logNorm γ ≤ (q' : ℝ) := Int.le_ceil _
      have h2 : (q' : ℝ) < u / M.logNorm γ + 1 := Int.ceil_lt_add_one _
      have hm1 : (q' : ℝ) * M.logNorm γ ≤ u := (div_le_iff_of_neg hneg).mp h1
      have hm2 : u + M.logNorm γ < (q' : ℝ) * M.logNorm γ := by
        have := (lt_div_iff_of_neg hneg).mp (by linarith : (q' : ℝ) - 1 < u / M.logNorm γ)
        linarith
      constructor <;> linarith
    change ‖iteratedDeriv n (fun w : ℝ ↦ f ((k : G) * M.expSection w)) u‖ ≤ C
    rw [hshift_eq q']
    exact hC ⟨(M.projNormOne (γ ^ (-q')) * k, u - (q' : ℝ) * M.logNorm γ),
      ⟨Set.mem_univ _, hmem⟩, rfl⟩
  · have hL_eq : L = M.logNorm γ := abs_of_pos hpos
    set q : ℤ := ⌊u / M.logNorm γ⌋
    have hmem : u - (q : ℝ) * M.logNorm γ ∈ Set.Icc (0 : ℝ) L := by
      have h1 : (q : ℝ) ≤ u / M.logNorm γ := Int.floor_le _
      have h2 : u / M.logNorm γ < (q : ℝ) + 1 := Int.lt_floor_add_one _
      have hm1 : (q : ℝ) * M.logNorm γ ≤ u := (le_div_iff₀ hpos).mp h1
      have hm2 : u < ((q : ℝ) + 1) * M.logNorm γ := (div_lt_iff₀ hpos).mp h2
      constructor <;> linarith
    change ‖iteratedDeriv n (fun w : ℝ ↦ f ((k : G) * M.expSection w)) u‖ ≤ C
    rw [hshift_eq q]
    exact hC ⟨(M.projNormOne (γ ^ (-q)) * k, u - (q : ℝ) * M.logNorm γ),
      ⟨Set.mem_univ _, hmem⟩, rfl⟩

instance : Zero (SmoothPeriodicModulated M γ) where
  zero :=
    ⟨fun _ ↦ 0, fun _ ↦ contDiff_const, fun n ↦ by
      have : (fun p : M.normOne × ℝ ↦ iteratedDeriv n (fun _ : ℝ ↦ (0 : ℂ)) p.2) = fun _ ↦ 0 := by
        ext p; exact iteratedDeriv_const_zero
      rw [this]; exact continuous_const,
      fun _ ↦ rfl⟩

instance : Add (SmoothPeriodicModulated M γ) where
  add f g :=
    ⟨fun x ↦ f x + g x,
      fun k ↦ (f.smoothSlice' k).add (g.smoothSlice' k),
      fun n ↦ by
        have heq : (fun p : M.normOne × ℝ ↦
              iteratedDeriv n (fun u : ℝ ↦ f ((p.1 : G) * M.expSection u) +
                g ((p.1 : G) * M.expSection u)) p.2) =
            fun p : M.normOne × ℝ ↦
              iteratedDeriv n (fun u : ℝ ↦ f ((p.1 : G) * M.expSection u)) p.2 +
              iteratedDeriv n (fun u : ℝ ↦ g ((p.1 : G) * M.expSection u)) p.2 := by
          ext ⟨k, u⟩
          exact iteratedDeriv_add ((f.smoothSlice' k).contDiffAt.of_le (mod_cast le_top))
            ((g.smoothSlice' k).contDiffAt.of_le (mod_cast le_top))
        rw [heq]
        exact (f.continuous_iteratedDerivSlice' n).add (g.continuous_iteratedDerivSlice' n),
      fun x ↦ congrArg₂ (· + ·) (f.periodic x) (g.periodic x)⟩

instance : Neg (SmoothPeriodicModulated M γ) where
  neg f :=
    ⟨fun x ↦ -f x,
      fun k ↦ (f.smoothSlice' k).neg,
      fun n ↦ by
        have heq : (fun p : M.normOne × ℝ ↦
              iteratedDeriv n (fun u : ℝ ↦ -f ((p.1 : G) * M.expSection u)) p.2) =
            fun p : M.normOne × ℝ ↦
              -iteratedDeriv n (fun u : ℝ ↦ f ((p.1 : G) * M.expSection u)) p.2 := by
          ext ⟨k, u⟩; exact iteratedDeriv_neg n _ u
        rw [heq]; exact (f.continuous_iteratedDerivSlice' n).neg,
      fun x ↦ congrArg Neg.neg (f.periodic x)⟩

instance : Sub (SmoothPeriodicModulated M γ) where
  sub f g :=
    ⟨fun x ↦ f x - g x,
      fun k ↦ (f.smoothSlice' k).sub (g.smoothSlice' k),
      fun n ↦ by
        have heq : (fun p : M.normOne × ℝ ↦
              iteratedDeriv n (fun u : ℝ ↦ f ((p.1 : G) * M.expSection u) -
                g ((p.1 : G) * M.expSection u)) p.2) =
            fun p : M.normOne × ℝ ↦
              iteratedDeriv n (fun u : ℝ ↦ f ((p.1 : G) * M.expSection u)) p.2 -
              iteratedDeriv n (fun u : ℝ ↦ g ((p.1 : G) * M.expSection u)) p.2 := by
          ext ⟨k, u⟩
          exact iteratedDeriv_sub ((f.smoothSlice' k).contDiffAt.of_le (mod_cast le_top))
            ((g.smoothSlice' k).contDiffAt.of_le (mod_cast le_top))
        rw [heq]
        exact (f.continuous_iteratedDerivSlice' n).sub (g.continuous_iteratedDerivSlice' n),
      fun x ↦ congrArg₂ (· - ·) (f.periodic x) (g.periodic x)⟩

instance : SMul ℂ (SmoothPeriodicModulated M γ) where
  smul c f :=
    ⟨fun x ↦ c * f x,
      fun k ↦ contDiff_const.mul (f.smoothSlice' k),
      fun n ↦ by
        have heq : (fun p : M.normOne × ℝ ↦
              iteratedDeriv n (fun u : ℝ ↦ c * f ((p.1 : G) * M.expSection u)) p.2) =
            fun p : M.normOne × ℝ ↦
              c * iteratedDeriv n (fun u : ℝ ↦ f ((p.1 : G) * M.expSection u)) p.2 := by
          ext ⟨k, u⟩
          exact iteratedDeriv_const_smul_field c (f := fun v ↦ f ((k : G) * M.expSection v))
        rw [heq]; exact continuous_const.mul (f.continuous_iteratedDerivSlice' n),
      fun x ↦ congrArg (c * ·) (f.periodic x)⟩

instance : SMul ℝ (SmoothPeriodicModulated M γ) where smul r f := (r : ℂ) • f

instance : SMul ℕ (SmoothPeriodicModulated M γ) where smul n f := (n : ℂ) • f

instance : SMul ℤ (SmoothPeriodicModulated M γ) where smul z f := (z : ℂ) • f

@[simp] theorem coe_zero : ⇑(0 : SmoothPeriodicModulated M γ) = 0 := rfl

@[simp] theorem coe_add (f g : SmoothPeriodicModulated M γ) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp] theorem coe_neg (f : SmoothPeriodicModulated M γ) : ⇑(-f) = -⇑f := rfl

@[simp] theorem coe_sub (f g : SmoothPeriodicModulated M γ) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp] theorem coe_smul (c : ℂ) (f : SmoothPeriodicModulated M γ) :
    ⇑(c • f) = fun x ↦ c * f x := rfl

@[simp] theorem coe_real_smul (r : ℝ) (f : SmoothPeriodicModulated M γ) :
    ⇑(r • f) = fun x ↦ (r : ℂ) * f x := rfl

instance : AddCommGroup (SmoothPeriodicModulated M γ) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ by ext g; change (n : ℂ) * f g = (n • (⇑f : G → ℂ)) g; simp [nsmul_eq_mul])
    (fun f z ↦ by ext g; change (z : ℂ) * f g = (z • (⇑f : G → ℂ)) g; simp [zsmul_eq_mul])

instance : Module ℂ (SmoothPeriodicModulated M γ) :=
  DFunLike.coe_injective.module ℂ
    { toFun := fun f ↦ (f : G → ℂ), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

noncomputable instance : Module ℝ (SmoothPeriodicModulated M γ) :=
  DFunLike.coe_injective.module ℝ
    { toFun := fun f ↦ (f : G → ℂ), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun r f ↦ by ext g; change (r : ℂ) * f g = r • f g; rw [Complex.real_smul])

instance : IsScalarTower ℝ ℂ (SmoothPeriodicModulated M γ) where
  smul_assoc r c f := by ext g; change ((r : ℂ) * c) * f g = (r : ℂ) * (c * f g); ring

/-- The $n$-th derivative supremum seminorm on `SmoothPeriodicModulated M γ` when
`M.logNorm γ ≠ 0`. -/
noncomputable def derivSeminorm (hγ : M.logNorm γ ≠ 0) (n : ℕ) :
    Seminorm ℂ (SmoothPeriodicModulated M γ) where
  toFun f := ⨆ p : M.normOne × ℝ,
    ‖iteratedDeriv n (fun u : ℝ ↦ f ((p.1 : G) * M.expSection u)) p.2‖
  map_zero' := by
    have hpt : ∀ p : M.normOne × ℝ,
        ‖iteratedDeriv n (fun u : ℝ ↦ (0 : SmoothPeriodicModulated M γ)
          ((p.1 : G) * M.expSection u)) p.2‖ = 0 := fun p ↦ by
      change ‖iteratedDeriv n (0 : ℝ → ℂ) p.2‖ = 0
      rw [iteratedDeriv_const_zero, norm_zero]
    simp_rw [hpt]; exact ciSup_const
  add_le' f g := by
    refine ciSup_le fun p ↦ ?_
    have hadd : iteratedDeriv n (fun u : ℝ ↦ (f + g) ((p.1 : G) * M.expSection u)) p.2 =
        iteratedDeriv n (fun u : ℝ ↦ f ((p.1 : G) * M.expSection u)) p.2 +
        iteratedDeriv n (fun u : ℝ ↦ g ((p.1 : G) * M.expSection u)) p.2 :=
      iteratedDeriv_add ((f.smoothSlice' p.1).contDiffAt.of_le (mod_cast le_top))
        ((g.smoothSlice' p.1).contDiffAt.of_le (mod_cast le_top))
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add
      (le_ciSup (f.bddAbove_norm_iteratedDeriv hγ n) p)
      (le_ciSup (g.bddAbove_norm_iteratedDeriv hγ n) p))
  neg' f := by
    congr 1; ext p
    have hneg : iteratedDeriv n (fun u : ℝ ↦ (-f) ((p.1 : G) * M.expSection u)) p.2 =
        -iteratedDeriv n (fun u : ℝ ↦ f ((p.1 : G) * M.expSection u)) p.2 :=
      iteratedDeriv_neg n _ p.2
    rw [hneg, norm_neg]
  smul' c f := by
    have hsmul : ∀ p : M.normOne × ℝ,
        ‖iteratedDeriv n (fun u : ℝ ↦ (c • f) ((p.1 : G) * M.expSection u)) p.2‖ =
          ‖c‖ * ‖iteratedDeriv n (fun u : ℝ ↦ f ((p.1 : G) * M.expSection u)) p.2‖ := fun p ↦ by
      have hsm : iteratedDeriv n (fun u : ℝ ↦ (c • f) ((p.1 : G) * M.expSection u)) p.2 =
          c * iteratedDeriv n (fun u : ℝ ↦ f ((p.1 : G) * M.expSection u)) p.2 :=
        iteratedDeriv_const_smul_field c (f := fun v ↦ f ((p.1 : G) * M.expSection v))
      rw [hsm, norm_mul]
    simp_rw [hsmul]
    rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]

theorem norm_iteratedDeriv_le_derivSeminorm (hγ : M.logNorm γ ≠ 0) (n : ℕ)
    (f : SmoothPeriodicModulated M γ) (k : M.normOne) (u : ℝ) :
    ‖iteratedDeriv n (fun v : ℝ ↦ f ((k : G) * M.expSection v)) u‖ ≤
      derivSeminorm hγ n f :=
  le_ciSup (f.bddAbove_norm_iteratedDeriv hγ n) (k, u)

theorem derivSeminorm_le_of_forall (hγ : M.logNorm γ ≠ 0) (n : ℕ)
    (f : SmoothPeriodicModulated M γ) {C : ℝ}
    (h : ∀ (k : M.normOne) (u : ℝ),
      ‖iteratedDeriv n (fun v : ℝ ↦ f ((k : G) * M.expSection v)) u‖ ≤ C) :
    derivSeminorm hγ n f ≤ C :=
  ciSup_le fun p ↦ h p.1 p.2

/-- Monotone $C^n$ seminorm family on `SmoothPeriodicModulated M γ`. -/
noncomputable def ckSeminorm (hγ : M.logNorm γ ≠ 0) :
    SeminormFamily ℂ (SmoothPeriodicModulated M γ) ℕ :=
  fun n ↦ ∑ j ∈ Finset.range (n + 1), derivSeminorm hγ j

private lemma finset_sum_derivSeminorm_apply (hγ : M.logNorm γ ≠ 0) (s : Finset ℕ)
    (f : SmoothPeriodicModulated M γ) :
    (∑ j ∈ s, derivSeminorm hγ j) f = ∑ j ∈ s, derivSeminorm hγ j f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem ckSeminorm_apply (hγ : M.logNorm γ ≠ 0) (n : ℕ) (f : SmoothPeriodicModulated M γ) :
    ckSeminorm hγ n f = ∑ j ∈ Finset.range (n + 1), derivSeminorm hγ j f :=
  finset_sum_derivSeminorm_apply hγ (Finset.range (n + 1)) f

theorem derivSeminorm_le_ckSeminorm (hγ : M.logNorm γ ≠ 0) {j n : ℕ} (hjn : j ≤ n)
    (f : SmoothPeriodicModulated M γ) :
    derivSeminorm hγ j f ≤ ckSeminorm hγ n f := by
  rw [ckSeminorm_apply]
  exact Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))

/-- Canonical uniform space structure on `SmoothPeriodicModulated M γ` when
`Fact (M.logNorm γ ≠ 0)`. -/
noncomputable instance instUniformSpace (M : ModulatedLCA G) (γ : G)
    [hγ : Fact (M.logNorm γ ≠ 0)] :
    UniformSpace (SmoothPeriodicModulated M γ) :=
  (SeminormFamily.moduleFilterBasis (ckSeminorm hγ.out)).toAddGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup (M : ModulatedLCA G) (γ : G)
    [hγ : Fact (M.logNorm γ ≠ 0)] :
    IsUniformAddGroup (SmoothPeriodicModulated M γ) :=
  (SeminormFamily.moduleFilterBasis (ckSeminorm hγ.out)).toAddGroupFilterBasis.isUniformAddGroup

theorem withSeminorms_ck (M : ModulatedLCA G) (γ : G) [hγ : Fact (M.logNorm γ ≠ 0)] :
    WithSeminorms (ckSeminorm hγ.out) := ⟨rfl⟩

instance instContinuousSMul (M : ModulatedLCA G) (γ : G) [Fact (M.logNorm γ ≠ 0)] :
    ContinuousSMul ℂ (SmoothPeriodicModulated M γ) :=
  (withSeminorms_ck M γ).continuousSMul

instance instContinuousSMulReal (M : ModulatedLCA G) (γ : G)
    [Fact (M.logNorm γ ≠ 0)] :
    ContinuousSMul ℝ (SmoothPeriodicModulated M γ) :=
  IsScalarTower.continuousSMul ℂ

instance instLocallyConvexSpace (M : ModulatedLCA G) (γ : G)
    [Fact (M.logNorm γ ≠ 0)] :
    LocallyConvexSpace ℝ (SmoothPeriodicModulated M γ) :=
  (withSeminorms_ck M γ).toLocallyConvexSpace

theorem norm_apply_le_derivSeminorm (hγ : M.logNorm γ ≠ 0) (f : SmoothPeriodicModulated M γ)
    (g : G) :
    ‖f g‖ ≤ derivSeminorm hγ 0 f := by
  have hraw := norm_iteratedDeriv_le_derivSeminorm hγ 0 f (M.projNormOne g) (M.logNorm g)
  rw [iteratedDeriv_zero, ← M.eq_projNormOne_mul_expSection g] at hraw
  exact hraw

instance instT2Space (M : ModulatedLCA G) (γ : G) [hγ : Fact (M.logNorm γ ≠ 0)] :
    T2Space (SmoothPeriodicModulated M γ) := by
  have _ : T1Space (SmoothPeriodicModulated M γ) :=
    (withSeminorms_ck M γ).T1_of_separating fun f hf ↦ by
      have hex : ∃ g : G, f g ≠ 0 := by
        by_contra! hall
        exact hf (by ext g; exact hall g)
      obtain ⟨g, hg⟩ := hex
      refine ⟨0, ne_of_gt ?_⟩
      exact (norm_pos_iff.mpr hg).trans_le
        ((norm_apply_le_derivSeminorm hγ.out f g).trans
          (derivSeminorm_le_ckSeminorm hγ.out le_rfl f))
  infer_instance

/-- Every character $\xi \in (\gamma^{\mathbb{Z}})^\perp$ defines a smooth $\gamma$-periodic
function in `SmoothPeriodicModulated M γ`. -/
noncomputable def ofAnnihilatorChar (M : ModulatedLCA G) {γ : G}
    (ξ : PontryaginDual G) (hξ : ξ γ = 1) : SmoothPeriodicModulated M γ :=
  have hchar_slice : ∃ t : ℝ, ∀ (k : M.normOne) (u : ℝ),
      (ξ ((k : G) * M.expSection u) : ℂ) =
        (ξ (k : G) : ℂ) * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) := by
    let ψ : PontryaginDual G :=
      { toFun := fun g ↦ ξ (M.expSection (M.logNorm g))
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by rw [M.logNorm_mul, M.expSection_add, map_mul]
        continuous_toFun := ξ.continuous.comp (M.continuous_expSection.comp M.continuous_logNorm) }
    have hψ_one : ∀ k : M.normOne, ψ (k : G) = 1 := fun k ↦ by
      change ξ (M.expSection (M.logNorm (k : G))) = 1
      have hk : M.logNorm (k : G) = 0 := M.logNorm_coe k
      rw [hk, M.expSection_zero, map_one]
    obtain ⟨t, ht, _⟩ := M.existsUnique_normPowerChar_of_eq_one_on_normOne ψ hψ_one
    refine ⟨t, fun k u ↦ ?_⟩
    rw [map_mul, Circle.coe_mul]
    congr 1
    have hu : ψ (M.expSection u) = M.normPowerChar t (M.expSection u) :=
      congr_arg (fun c : PontryaginDual G ↦ c (M.expSection u)) ht
    have hψ_eq : ψ (M.expSection u) = ξ (M.expSection u) := by
      change ξ (M.expSection (M.logNorm (M.expSection u))) = ξ (M.expSection u)
      rw [M.logNorm_expSection]
    have hval : ξ (M.expSection u) = M.normPowerChar t (M.expSection u) := hψ_eq.symm.trans hu
    rw [hval, M.normPowerChar_apply, M.logNorm_expSection]
  let t : ℝ := hchar_slice.choose
  have ht : ∀ (k : M.normOne) (u : ℝ),
      (ξ ((k : G) * M.expSection u) : ℂ) =
        (ξ (k : G) : ℂ) * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) :=
    hchar_slice.choose_spec
  have hexp_smooth :
      ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ Complex.exp ((Complex.I * (t : ℂ)) * (u : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hexp_eq : ∀ u : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) =
      Complex.exp ((Complex.I * (t : ℂ)) * (u : ℂ)) := fun u ↦ by
    congr 1; push_cast; ring
  ⟨fun g ↦ (ξ g : ℂ),
    fun k ↦ by
      have hs : (fun u : ℝ ↦ (ξ ((k : G) * M.expSection u) : ℂ)) =
          fun u : ℝ ↦ (ξ (k : G) : ℂ) * Complex.exp ((Complex.I * (t : ℂ)) * (u : ℂ)) := by
        ext u; rw [ht k u, hexp_eq u]
      rw [hs]
      exact contDiff_const.mul hexp_smooth,
    fun n ↦ by
      have hfun : (fun p : M.normOne × ℝ ↦
            iteratedDeriv n (fun u : ℝ ↦ (ξ ((p.1 : G) * M.expSection u) : ℂ)) p.2) =
          fun p : M.normOne × ℝ ↦ (ξ (p.1 : G) : ℂ) *
            iteratedDeriv n (fun u : ℝ ↦ Complex.exp ((Complex.I * (t : ℂ)) * (u : ℂ))) p.2 := by
        ext ⟨k, u⟩
        have hs : (fun v : ℝ ↦ (ξ ((k : G) * M.expSection v) : ℂ)) =
            fun v : ℝ ↦ (ξ (k : G) : ℂ) * Complex.exp ((Complex.I * (t : ℂ)) * (v : ℂ)) := by
          ext v; rw [ht k v, hexp_eq v]
        rw [hs]
        exact iteratedDeriv_const_smul_field (ξ (k : G) : ℂ)
          (f := fun v : ℝ ↦ Complex.exp ((Complex.I * (t : ℂ)) * (v : ℂ))) (n := n) (x := u)
      rw [hfun]
      exact (continuous_subtype_val.comp
        (ξ.continuous.comp (continuous_subtype_val.comp continuous_fst))).mul
        ((ExpSchwartzReal.contDiff_iteratedDeriv_of_smooth hexp_smooth n).continuous.comp
          continuous_snd),
    fun g ↦ by rw [map_mul, hξ, one_mul]⟩

@[simp, grind =]
theorem ofAnnihilatorChar_apply {ξ : PontryaginDual G} (hξ : ξ γ = 1) (g : G) :
    ofAnnihilatorChar M ξ hξ g = (ξ g : ℂ) := rfl

end SmoothPeriodicModulated

end SmoothPeriodicModulatedSpace

/-! ### 2. Isotypic subspace $\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$ and identification with
$C^\infty(\mathbb{R}/|\log|\gamma|_G|\mathbb{Z})$ -/

section SmoothPeriodicIsotypic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

namespace SmoothPeriodicModulated

variable {M : ModulatedLCA G} {γ : G}

/-- The **$\chi|_{G_1}$-homogeneous closed subspace** $\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$
of `SmoothPeriodicModulated M γ`. -/
def isotypicSubspace (M : ModulatedLCA G) (γ : G) (χ : PontryaginDual G) :
    Submodule ℂ (SmoothPeriodicModulated M γ) where
  carrier := {f : SmoothPeriodicModulated M γ |
    ∀ (k : M.normOne) (g : G), f ((k : G) * g) = (χ (k : G) : ℂ) * f g}
  add_mem' {f₁ f₂} h₁ h₂ k g := by
    change f₁ ((k : G) * g) + f₂ ((k : G) * g) = (χ (k : G) : ℂ) * (f₁ g + f₂ g)
    rw [h₁ k g, h₂ k g]
    exact (mul_add _ _ _).symm
  zero_mem' k g := by
    change (0 : ℂ) = (χ (k : G) : ℂ) * (0 : ℂ)
    exact (mul_zero _).symm
  smul_mem' c {f} hf k g := by
    change c * f ((k : G) * g) = (χ (k : G) : ℂ) * (c * f g)
    rw [hf k g]
    exact mul_left_comm _ _ _

@[simp, grind =]
theorem mem_isotypicSubspace_iff (χ : PontryaginDual G) (f : SmoothPeriodicModulated M γ) :
    f ∈ isotypicSubspace M γ χ ↔
      ∀ (k : M.normOne) (g : G), f ((k : G) * g) = (χ (k : G) : ℂ) * f g := Iff.rfl

/-- Point evaluation `f ↦ f h` is continuous on `SmoothPeriodicModulated M γ`. -/
theorem continuous_eval (M : ModulatedLCA G) (γ : G) [hγ : Fact (M.logNorm γ ≠ 0)] (h : G) :
    Continuous (fun f : SmoothPeriodicModulated M γ ↦ f h) := by
  let ev : SmoothPeriodicModulated M γ →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f h
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (withSeminorms_ck M γ).continuous_of_isBounded (norm_withSeminorms ℂ ℂ) ev
    fun _ ↦ ⟨{0}, 1, fun f ↦ by
      simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
      exact (norm_apply_le_derivSeminorm hγ.out f h).trans
        (derivSeminorm_le_ckSeminorm hγ.out le_rfl f)⟩

/-- `isotypicSubspace M γ χ` is closed in `SmoothPeriodicModulated M γ`. -/
theorem isClosed_isotypicSubspace (M : ModulatedLCA G) {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)]
    (χ : PontryaginDual G) :
    IsClosed (isotypicSubspace M γ χ : Set (SmoothPeriodicModulated M γ)) := by
  have heq : (isotypicSubspace M γ χ : Set (SmoothPeriodicModulated M γ)) =
      ⋂ (k : M.normOne), ⋂ (g : G),
        {f : SmoothPeriodicModulated M γ | f ((k : G) * g) - (χ (k : G) : ℂ) * f g = 0} := by
    ext f; simp [Set.mem_iInter, sub_eq_zero]
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_iInter fun g ↦
    isClosed_singleton.preimage
      ((continuous_eval M γ ((k : G) * g)).sub
        (continuous_const.mul (continuous_eval M γ g)))

/-- The $m$-th character `fiberCharacter γ χ m` belongs to `isotypicSubspace M γ χ`. -/
noncomputable def fiberCharElem (M : ModulatedLCA G) {γ : G} (hγ : M.logNorm γ ≠ 0)
    (χ : PontryaginDual G) (m : ℤ) : isotypicSubspace M γ χ :=
  ⟨ofAnnihilatorChar M (M.fiberCharacter γ χ m)
    (M.fiberCharacter_mem_annihilatorFiber hγ χ m).1,
    fun k g ↦ by
      rw [ofAnnihilatorChar_apply, ofAnnihilatorChar_apply, map_mul, Circle.coe_mul,
        (M.fiberCharacter_mem_annihilatorFiber hγ χ m).2 k]⟩

@[simp, grind =]
theorem coe_fiberCharElem (hγ : M.logNorm γ ≠ 0) (χ : PontryaginDual G) (m : ℤ) (g : G) :
    (fiberCharElem M hγ χ m : SmoothPeriodicModulated M γ) g = (M.fiberCharacter γ χ m g : ℂ) := rfl

/-- Auxiliary character $g \mapsto \chi(\tau(e^{\log|g|_G}))$ used to extract the section
frequency `sectionPhaseParam M χ`. -/
noncomputable def sectionAuxChar (M : ModulatedLCA G) (χ : PontryaginDual G) :
    PontryaginDual G where
  toFun g := χ (M.expSection (M.logNorm g))
  map_one' := by simp
  map_mul' g₁ g₂ := by rw [M.logNorm_mul, M.expSection_add, map_mul]
  continuous_toFun := χ.continuous.comp (M.continuous_expSection.comp M.continuous_logNorm)

lemma sectionAuxChar_on_normOne (M : ModulatedLCA G) (χ : PontryaginDual G)
    (k : M.normOne) : sectionAuxChar M χ (k : G) = 1 := by
  change χ (M.expSection (M.logNorm (k : G))) = 1
  have hk : M.logNorm (k : G) = 0 := M.logNorm_coe k
  rw [hk, M.expSection_zero, map_one]

/-- The real frequency parameter of $u \mapsto \chi(\tau(e^u))$ (`sectionPhaseParam M χ`). -/
noncomputable def sectionPhaseParam (M : ModulatedLCA G) (χ : PontryaginDual G) : ℝ :=
  (M.existsUnique_normPowerChar_of_eq_one_on_normOne (sectionAuxChar M χ)
    (sectionAuxChar_on_normOne M χ)).choose

/-- Exact formula for `χ (τ(exp u))` via `sectionPhaseParam M χ`. -/
theorem chi_expSection_eq (M : ModulatedLCA G) (χ : PontryaginDual G) (u : ℝ) :
    (χ (M.expSection u) : ℂ) =
      Complex.exp (Complex.I * ((sectionPhaseParam M χ * u : ℝ) : ℂ)) := by
  have hspec := (M.existsUnique_normPowerChar_of_eq_one_on_normOne (sectionAuxChar M χ)
    (sectionAuxChar_on_normOne M χ)).choose_spec.1
  have hu := congr_arg (fun c : PontryaginDual G ↦ c (M.expSection u)) hspec
  have haux : sectionAuxChar M χ (M.expSection u) = χ (M.expSection u) := by
    change χ (M.expSection (M.logNorm (M.expSection u))) = χ (M.expSection u)
    rw [M.logNorm_expSection]
  have hval : χ (M.expSection u) = M.normPowerChar (sectionPhaseParam M χ) (M.expSection u) :=
    haux.symm.trans hu
  rw [hval, M.normPowerChar_apply, M.logNorm_expSection]

/-- The real exponential twist parameter
`twistRate M γ χ = phaseParam M γ χ - sectionPhaseParam M χ`, satisfying
`χ(k_γ) * exp(i * twistRate * log|γ|_G) = 1` where `k_γ = projNormOne γ`. -/
noncomputable def twistRate (M : ModulatedLCA G) (γ : G) (χ : PontryaginDual G) : ℝ :=
  M.phaseParam γ χ - sectionPhaseParam M χ

theorem twistRate_def (M : ModulatedLCA G) (γ : G) (χ : PontryaginDual G) :
    twistRate M γ χ = M.phaseParam γ χ - sectionPhaseParam M χ := rfl

/-- Key cocycle cancellation:
`χ(projNormOne γ) * exp(-i * twistRate M γ χ * log |γ|_G) = 1`. -/
theorem chi_normOnePart_mul_exp_neg_twist (M : ModulatedLCA G) {γ : G}
    (hγ : M.logNorm γ ≠ 0) (χ : PontryaginDual G) :
    (χ (M.projNormOne γ : G) : ℂ) *
      Complex.exp (Complex.I * ((-(twistRate M γ χ) * M.logNorm γ : ℝ) : ℂ)) = 1 := by
  have hγ_split : (χ γ : ℂ) =
      (χ (M.projNormOne γ : G) : ℂ) * (χ (M.expSection (M.logNorm γ)) : ℂ) := by
    conv_lhs => rw [M.eq_projNormOne_mul_expSection γ]
    rw [map_mul, Circle.coe_mul]
  have hphase : Complex.exp (Complex.I * ((M.phaseParam γ χ * M.logNorm γ : ℝ) : ℂ)) =
      (χ γ : ℂ) := by
    have h := congr_arg (Subtype.val : Circle → ℂ) (M.circle_exp_phaseParam_mul_logNorm hγ χ)
    rw [Circle.coe_exp, mul_comm] at h
    exact h
  have hexp :
      Complex.exp (Complex.I * ((-(twistRate M γ χ) * M.logNorm γ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((sectionPhaseParam M χ * M.logNorm γ : ℝ) : ℂ)) /
          Complex.exp (Complex.I * ((M.phaseParam γ χ * M.logNorm γ : ℝ) : ℂ)) := by
    rw [← Complex.exp_sub]
    congr 1; simp only [twistRate]; push_cast; ring
  rw [hexp, ← chi_expSection_eq, hphase, hγ_split]
  have hne : (χ (M.projNormOne γ : G) : ℂ) * (χ (M.expSection (M.logNorm γ)) : ℂ) ≠ 0 :=
    mul_ne_zero (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
  field_simp [hne]

/-- The real exponential weight `u ↦ exp(i * twistRate M γ χ * u)` is `C^∞`. -/
lemma contDiff_twistExp (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ Complex.exp (Complex.I * ((t * u : ℝ) : ℂ))) := by
  have hfun : (fun u : ℝ ↦ Complex.exp (Complex.I * ((t * u : ℝ) : ℂ))) =
      fun u : ℝ ↦ Complex.exp ((Complex.I * (t : ℂ)) * (u : ℂ)) := by
    ext u; congr 1; push_cast; ring
  rw [hfun]
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

lemma iteratedDeriv_twistExp (t : ℝ) (n : ℕ) (u : ℝ) :
    iteratedDeriv n (fun v : ℝ ↦ Complex.exp (Complex.I * ((t * v : ℝ) : ℂ))) u =
      (Complex.I * (t : ℂ)) ^ n * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) := by
  set c : ℂ := Complex.I * (t : ℂ)
  have hfun : (fun v : ℝ ↦ Complex.exp (Complex.I * ((t * v : ℝ) : ℂ))) =
      fun v : ℝ ↦ Complex.exp (c * (v : ℂ)) := by
    ext v; congr 1; push_cast; ring
  have hc_deriv : ∀ (k : ℕ) (x : ℝ),
      iteratedDeriv k (fun v : ℝ ↦ Complex.exp (c * (v : ℂ))) x =
        c ^ k * Complex.exp (c * (x : ℂ)) := fun k ↦ by
    induction k with
    | zero => intro x; simp [iteratedDeriv_zero]
    | succ k ih =>
      intro x
      rw [iteratedDeriv_succ]
      have hfn : iteratedDeriv k (fun v : ℝ ↦ Complex.exp (c * (v : ℂ))) =
          fun v : ℝ ↦ c ^ k * Complex.exp (c * (v : ℂ)) := funext ih
      rw [hfn]
      have hd : HasDerivAt (fun v : ℝ ↦ c ^ k * Complex.exp (c * (v : ℂ)))
          (c ^ k * (Complex.exp (c * (x : ℂ)) * c)) x := by
        have h1 : HasDerivAt (fun v : ℝ ↦ c * (v : ℂ)) c x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        exact (h1.cexp).const_mul (c ^ k)
      rw [hd.deriv]; ring
  rw [hfun, hc_deriv n u]
  congr 2; push_cast; ring

scoped instance instFactAbsLogNormPos (M : ModulatedLCA G)
    (γ : G) [hγ : Fact (M.logNorm γ ≠ 0)] :
    Fact (0 < |M.logNorm γ|) := ⟨abs_pos.mpr hγ.out⟩

/-- **Topological linear isomorphism**
$\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}}) \simeq_L C^\infty(\mathbb{R}/|\log|\gamma|_G|\mathbb{Z})$
sending $f \mapsto (u \mapsto e^{i \cdot \mathrm{twistRate} \cdot u} f(\tau(e^u)))$. -/
noncomputable def isotypicEquivPeriodic (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    isotypicSubspace M γ χ ≃L[ℂ] SmoothPeriodic |M.logNorm γ| :=
  have hL : Fact (0 < |M.logNorm γ|) := ⟨abs_pos.mpr hγ.out⟩
  let L : ℝ := |M.logNorm γ|
  let twist : ℝ := twistRate M γ χ
  let ePos : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ((twist * u : ℝ) : ℂ))
  let eNeg : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ((-twist * u : ℝ) : ℂ))
  have hePos_smooth : ContDiff ℝ (⊤ : ℕ∞) ePos := contDiff_twistExp twist
  have heNeg_smooth : ContDiff ℝ (⊤ : ℕ∞) eNeg := contDiff_twistExp (-twist)
  have hePos_mul_eNeg : ∀ u : ℝ, ePos u * eNeg u = 1 := fun u ↦ by
    dsimp only [ePos, eNeg]
    rw [← Complex.exp_add]
    have : Complex.I * ((twist * u : ℝ) : ℂ) + Complex.I * ((-twist * u : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero]
  have hper_signed : ∀ (f : isotypicSubspace M γ χ) (u : ℝ),
      ePos (u + M.logNorm γ) * f.1 (M.expSection (u + M.logNorm γ)) =
        ePos u * f.1 (M.expSection u) := fun ⟨f, hf⟩ u ↦ by
    have hγ_act : f (γ * M.expSection u) = f (M.expSection u) := f.periodic (M.expSection u)
    have hsplit : γ * M.expSection u =
        (M.projNormOne γ : G) * M.expSection (u + M.logNorm γ) := by
      conv_lhs => rw [M.eq_projNormOne_mul_expSection γ]
      rw [mul_assoc, ← M.expSection_add, add_comm (M.logNorm γ) u]
    rw [hsplit, hf (M.projNormOne γ) (M.expSection (u + M.logNorm γ))] at hγ_act
    have hcancel := chi_normOnePart_mul_exp_neg_twist M hγ.out χ
    have hstep : ePos (u + M.logNorm γ) =
        ePos u * (Complex.exp (Complex.I * ((-(twist) * M.logNorm γ : ℝ) : ℂ)))⁻¹ := by
      dsimp only [ePos]
      rw [← Complex.exp_neg, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hstep, ← hγ_act]
    have hne : Complex.exp (Complex.I * ((-(twist) * M.logNorm γ : ℝ) : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    calc ePos u * (Complex.exp (Complex.I * ((-(twist) * M.logNorm γ : ℝ) : ℂ)))⁻¹ *
            f (M.expSection (u + M.logNorm γ))
        = ePos u * ((χ (M.projNormOne γ : G) : ℂ) *
            Complex.exp (Complex.I * ((-(twist) * M.logNorm γ : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((-(twist) * M.logNorm γ : ℝ) : ℂ)))⁻¹ *
            f (M.expSection (u + M.logNorm γ)) := by rw [hcancel, mul_one]
      _ = ePos u * ((χ (M.projNormOne γ : G) : ℂ) * f (M.expSection (u + M.logNorm γ))) := by
          field_simp [hne]
  let toLin : isotypicSubspace M γ χ →ₗ[ℂ] SmoothPeriodic L :=
    { toFun := fun f ↦
        ⟨fun u ↦ ePos u * f.1 (M.expSection u),
          hePos_smooth.mul (by
            have hslice1 : (fun u : ℝ ↦ f.1 (M.expSection u)) =
                fun u : ℝ ↦ f.1 ((1 : G) * M.expSection u) := by ext u; rw [one_mul]
            rw [hslice1]; exact f.1.smoothSlice' 1),
          fun u ↦ by
            dsimp only
            rcases lt_or_gt_of_ne hγ.out with hneg | hpos
            · have hL_eq : L = -M.logNorm γ := abs_of_neg hneg
              rw [hL_eq]
              have h1 := (hper_signed f (u + -M.logNorm γ)).symm
              simpa [add_neg_cancel_right] using h1
            · have hL_eq : L = M.logNorm γ := abs_of_pos hpos
              rw [hL_eq]; exact hper_signed f u⟩
      map_add' := fun f g ↦ by
        ext u
        change ePos u * (f.1 (M.expSection u) + g.1 (M.expSection u)) =
          ePos u * f.1 (M.expSection u) + ePos u * g.1 (M.expSection u)
        exact mul_add _ _ _
      map_smul' := fun c f ↦ by
        ext u
        change ePos u * (c * f.1 (M.expSection u)) = c * (ePos u * f.1 (M.expSection u))
        exact mul_left_comm _ _ _ }
  let invFunRaw : SmoothPeriodic L → SmoothPeriodicModulated M γ := fun h ↦
    ⟨fun g ↦ (χ (M.projNormOne g : G) : ℂ) * eNeg (M.logNorm g) * h (M.logNorm g),
      fun k ↦ by
        have hs : (fun u : ℝ ↦
              (χ (M.projNormOne ((k : G) * M.expSection u) : G) : ℂ) *
                eNeg (M.logNorm ((k : G) * M.expSection u)) *
                h (M.logNorm ((k : G) * M.expSection u))) =
            fun u : ℝ ↦ (χ (k : G) : ℂ) * (eNeg u * h u) := by
          ext u
          have hk_log : M.logNorm (k : G) = 0 := M.logNorm_coe k
          simp [hk_log, mul_assoc]
        rw [hs]
        exact contDiff_const.mul (heNeg_smooth.mul h.smooth),
      fun n ↦ by
        have hfun : (fun p : M.normOne × ℝ ↦
              iteratedDeriv n (fun u : ℝ ↦
                (χ (M.projNormOne ((p.1 : G) * M.expSection u) : G) : ℂ) *
                  eNeg (M.logNorm ((p.1 : G) * M.expSection u)) *
                  h (M.logNorm ((p.1 : G) * M.expSection u))) p.2) =
            fun p : M.normOne × ℝ ↦ (χ (p.1 : G) : ℂ) *
              iteratedDeriv n (fun u : ℝ ↦ eNeg u * h u) p.2 := by
          ext ⟨k, u⟩
          have hs : (fun v : ℝ ↦
                (χ (M.projNormOne ((k : G) * M.expSection v) : G) : ℂ) *
                  eNeg (M.logNorm ((k : G) * M.expSection v)) *
                  h (M.logNorm ((k : G) * M.expSection v))) =
              fun v : ℝ ↦ (χ (k : G) : ℂ) * (eNeg v * h v) := by
            ext v
            have hk_log : M.logNorm (k : G) = 0 := M.logNorm_coe k
            simp [hk_log, mul_assoc]
          rw [hs]
          exact iteratedDeriv_const_smul_field (χ (k : G) : ℂ)
            (f := fun v ↦ eNeg v * h v) (n := n) (x := u)
        rw [hfun]
        exact (continuous_subtype_val.comp
          (χ.continuous.comp (continuous_subtype_val.comp continuous_fst))).mul
          ((ExpSchwartzReal.contDiff_iteratedDeriv_of_smooth
            (heNeg_smooth.mul h.smooth) n).continuous.comp continuous_snd),
      fun g ↦ by
        simp only [ModulatedLCA.projNormOne_mul, ModulatedLCA.logNorm_mul, Subgroup.coe_mul,
          map_mul, Circle.coe_mul]
        have hper_h : h (M.logNorm γ + M.logNorm g) = h (M.logNorm g) := by
          rcases lt_or_gt_of_ne hγ.out with hneg | hpos
          · have hL_eq : L = -M.logNorm γ := abs_of_neg hneg
            have h1 : h (M.logNorm γ + M.logNorm g + L) = h (M.logNorm γ + M.logNorm g) :=
              h.periodic (M.logNorm γ + M.logNorm g)
            have h2 : M.logNorm γ + M.logNorm g + L = M.logNorm g := by rw [hL_eq]; ring
            rw [h2] at h1
            exact h1.symm
          · have hL_eq : L = M.logNorm γ := abs_of_pos hpos
            have h1 : h (M.logNorm g + L) = h (M.logNorm g) := h.periodic (M.logNorm g)
            have h2 : M.logNorm g + L = M.logNorm γ + M.logNorm g := by rw [hL_eq]; ring
            rw [h2] at h1
            exact h1
        rw [hper_h]
        have heNeg_add : eNeg (M.logNorm γ + M.logNorm g) =
            Complex.exp (Complex.I * ((-(twist) * M.logNorm γ : ℝ) : ℂ)) * eNeg (M.logNorm g) := by
          dsimp only [eNeg]
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [heNeg_add]
        have hcancel := chi_normOnePart_mul_exp_neg_twist M hγ.out χ
        calc (χ (M.projNormOne γ : G) : ℂ) * (χ (M.projNormOne g : G) : ℂ) *
              (Complex.exp (Complex.I * ((-(twist) * M.logNorm γ : ℝ) : ℂ)) * eNeg (M.logNorm g)) *
              h (M.logNorm g)
            = ((χ (M.projNormOne γ : G) : ℂ) *
                Complex.exp (Complex.I * ((-(twist) * M.logNorm γ : ℝ) : ℂ))) *
                ((χ (M.projNormOne g : G) : ℂ) * eNeg (M.logNorm g) * h (M.logNorm g)) := by ring
          _ = (χ (M.projNormOne g : G) : ℂ) * eNeg (M.logNorm g) * h (M.logNorm g) := by
              rw [hcancel, one_mul]⟩
  have hinv_mem : ∀ h : SmoothPeriodic L, invFunRaw h ∈ isotypicSubspace M γ χ := fun h k g ↦ by
    change (χ (M.projNormOne ((k : G) * g) : G) : ℂ) * eNeg (M.logNorm ((k : G) * g)) *
        h (M.logNorm ((k : G) * g)) =
      (χ (k : G) : ℂ) * ((χ (M.projNormOne g : G) : ℂ) * eNeg (M.logNorm g) * h (M.logNorm g))
    have hk_log : M.logNorm (k : G) = 0 := M.logNorm_coe k
    simp only [ModulatedLCA.projNormOne_mul, ModulatedLCA.projNormOne_coe,
      ModulatedLCA.logNorm_mul, hk_log, zero_add, Subgroup.coe_mul, map_mul, Circle.coe_mul]
    ring
  let invLin : SmoothPeriodic L →ₗ[ℂ] isotypicSubspace M γ χ :=
    { toFun := fun h ↦ ⟨invFunRaw h, hinv_mem h⟩
      map_add' := fun h₁ h₂ ↦ by
        apply Subtype.ext; ext g
        change (χ (M.projNormOne g : G) : ℂ) * eNeg (M.logNorm g) *
            (h₁ (M.logNorm g) + h₂ (M.logNorm g)) =
          (χ (M.projNormOne g : G) : ℂ) * eNeg (M.logNorm g) * h₁ (M.logNorm g) +
          (χ (M.projNormOne g : G) : ℂ) * eNeg (M.logNorm g) * h₂ (M.logNorm g)
        exact mul_add _ _ _
      map_smul' := fun c h ↦ by
        apply Subtype.ext; ext g
        change (χ (M.projNormOne g : G) : ℂ) * eNeg (M.logNorm g) * (c * h (M.logNorm g)) =
          c * ((χ (M.projNormOne g : G) : ℂ) * eNeg (M.logNorm g) * h (M.logNorm g))
        exact mul_left_comm _ _ _ }
  have hleft : ∀ f : isotypicSubspace M γ χ, invLin (toLin f) = f := fun ⟨f, hf⟩ ↦ by
    apply Subtype.ext; ext g
    change (χ (M.projNormOne g : G) : ℂ) * eNeg (M.logNorm g) *
        (ePos (M.logNorm g) * f (M.expSection (M.logNorm g))) = f g
    have hmul : eNeg (M.logNorm g) * ePos (M.logNorm g) = 1 := by
      rw [mul_comm]; exact hePos_mul_eNeg (M.logNorm g)
    calc (χ (M.projNormOne g : G) : ℂ) * eNeg (M.logNorm g) *
            (ePos (M.logNorm g) * f (M.expSection (M.logNorm g)))
        = (χ (M.projNormOne g : G) : ℂ) * (eNeg (M.logNorm g) * ePos (M.logNorm g)) *
            f (M.expSection (M.logNorm g)) := by ring
      _ = (χ (M.projNormOne g : G) : ℂ) * f (M.expSection (M.logNorm g)) := by rw [hmul, mul_one]
      _ = f ((M.projNormOne g : G) * M.expSection (M.logNorm g)) := (hf _ _).symm
      _ = f g := by rw [← M.eq_projNormOne_mul_expSection g]
  have hright : ∀ h : SmoothPeriodic L, toLin (invLin h) = h := fun h ↦ by
    ext u
    change ePos u * ((χ (M.projNormOne (M.expSection u) : G) : ℂ) *
        eNeg (M.logNorm (M.expSection u)) * h (M.logNorm (M.expSection u))) = h u
    simp only [ModulatedLCA.projNormOne_expSection, OneMemClass.coe_one, map_one,
      Circle.coe_one, one_mul, ModulatedLCA.logNorm_expSection]
    rw [← mul_assoc, hePos_mul_eNeg u, one_mul]
  have hws_sub := Topology.IsInducing.withSeminorms (withSeminorms_ck M γ)
    (f := (isotypicSubspace M γ χ).subtype) IsInducing.subtypeVal
  have hleib_bound : ∀ (t : ℝ) (j : ℕ) (φ : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ →
      ∀ u : ℝ, ‖iteratedDeriv j (fun v ↦ Complex.exp (Complex.I * ((t * v : ℝ) : ℂ)) * φ v) u‖ ≤
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |t| ^ i * ‖iteratedDeriv (j - i) φ u‖ := by
    intro t j φ hφ u
    have hleib : iteratedDeriv j (fun v ↦ Complex.exp (Complex.I * ((t * v : ℝ) : ℂ)) * φ v) u =
        ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℂ) *
            iteratedDeriv i (fun v ↦ Complex.exp (Complex.I * ((t * v : ℝ) : ℂ))) u *
            iteratedDeriv (j - i) φ u := by
      have h1 := iteratedDeriv_mul (n := j) (x := u)
        ((contDiff_twistExp t).contDiffAt.of_le (mod_cast le_top))
        (hφ.contDiffAt.of_le (mod_cast le_top))
      change iteratedDeriv j ((fun v ↦ Complex.exp (Complex.I * ((t * v : ℝ) : ℂ))) * φ) u = _
      simpa only [mul_assoc] using h1
    rw [hleib]
    calc ‖∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℂ) *
              iteratedDeriv i (fun v ↦ Complex.exp (Complex.I * ((t * v : ℝ) : ℂ))) u *
              iteratedDeriv (j - i) φ u‖
        ≤ ∑ i ∈ Finset.range (j + 1),
            ‖(j.choose i : ℂ) *
              iteratedDeriv i (fun v ↦ Complex.exp (Complex.I * ((t * v : ℝ) : ℂ))) u *
              iteratedDeriv (j - i) φ u‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * |t| ^ i * ‖iteratedDeriv (j - i) φ u‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedDeriv_twistExp t i u, norm_mul, norm_mul, norm_mul, norm_pow, norm_mul,
            Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
          have hn1 : ‖Complex.exp (Complex.I * ((t * u : ℝ) : ℂ))‖ = 1 := by
            rw [show Complex.I * ((t * u : ℝ) : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I]
          rw [hn1, mul_one]
  have hcont_to : Continuous toLin :=
    hws_sub.continuous_of_isBounded (SmoothPeriodic.withSeminorms_ck (L := L)) toLin fun n ↦ by
      set C : ℝ := ∑ j ∈ Finset.range (n + 1),
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |twist| ^ i
      have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      refine ⟨{n}, ⟨C, hC_nn⟩, fun f ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton]
      change SmoothPeriodic.ckSeminorm hL.out n (toLin f) ≤ C * ckSeminorm hγ.out n f.1
      rw [SmoothPeriodic.ckSeminorm_apply]
      calc ∑ j ∈ Finset.range (n + 1), SmoothPeriodic.derivSeminorm hL.out j (toLin f)
          ≤ ∑ j ∈ Finset.range (n + 1),
              (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |twist| ^ i) *
                ckSeminorm hγ.out n f.1 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            refine SmoothPeriodic.derivSeminorm_le_of_forall hL.out j (toLin f) fun u ↦ ?_
            have hslice1 : (fun v : ℝ ↦ f.1 (M.expSection v)) =
                fun v : ℝ ↦ f.1 ((1 : G) * M.expSection v) := by ext v; rw [one_mul]
            have hbd := hleib_bound twist j (fun v ↦ f.1 (M.expSection v))
              (by rw [hslice1]; exact f.1.smoothSlice' 1) u
            refine hbd.trans ?_
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hji : j - i ≤ n := (Nat.sub_le j i).trans hjn
            have hd_le : ‖iteratedDeriv (j - i) (fun v ↦ f.1 (M.expSection v)) u‖ ≤
                ckSeminorm hγ.out n f.1 := by
              rw [hslice1]
              exact (norm_iteratedDeriv_le_derivSeminorm hγ.out (j - i) f.1 1 u).trans
                (derivSeminorm_le_ckSeminorm hγ.out hji f.1)
            exact mul_le_mul_of_nonneg_left hd_le (by positivity)
        _ = C * ckSeminorm hγ.out n f.1 := by rw [← Finset.sum_mul]
  have hcont_inv : Continuous invLin :=
    (SmoothPeriodic.withSeminorms_ck (L := L)).continuous_of_isBounded hws_sub invLin fun n ↦ by
      set C : ℝ := ∑ j ∈ Finset.range (n + 1),
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |-twist| ^ i
      have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      refine ⟨{n}, ⟨C, hC_nn⟩, fun h ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton]
      change ckSeminorm hγ.out n (invFunRaw h) ≤ C * SmoothPeriodic.ckSeminorm hL.out n h
      rw [ckSeminorm_apply]
      calc ∑ j ∈ Finset.range (n + 1), derivSeminorm hγ.out j (invFunRaw h)
          ≤ ∑ j ∈ Finset.range (n + 1),
              (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |-twist| ^ i) *
                SmoothPeriodic.ckSeminorm hL.out n h := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            refine derivSeminorm_le_of_forall hγ.out j (invFunRaw h) fun k u ↦ ?_
            have hs : (fun v : ℝ ↦ invFunRaw h ((k : G) * M.expSection v)) =
                fun v : ℝ ↦ (χ (k : G) : ℂ) * (eNeg v * h v) := by
              ext v
              have hk_log : M.logNorm (k : G) = 0 := M.logNorm_coe k
              change (χ (M.projNormOne ((k : G) * M.expSection v) : G) : ℂ) *
                  eNeg (M.logNorm ((k : G) * M.expSection v)) *
                  h (M.logNorm ((k : G) * M.expSection v)) = _
              simp [hk_log, mul_assoc]
            rw [hs]
            have hsm : iteratedDeriv j (fun v : ℝ ↦ (χ (k : G) : ℂ) * (eNeg v * h v)) u =
                (χ (k : G) : ℂ) * iteratedDeriv j (fun v : ℝ ↦ eNeg v * h v) u :=
              iteratedDeriv_const_smul_field (χ (k : G) : ℂ)
                (f := fun v ↦ eNeg v * h v) (n := j) (x := u)
            rw [hsm, norm_mul, Circle.norm_coe, one_mul]
            have hbd := hleib_bound (-twist) j (⇑h) h.smooth u
            refine hbd.trans ?_
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hji : j - i ≤ n := (Nat.sub_le j i).trans hjn
            have hd_le : ‖iteratedDeriv (j - i) h u‖ ≤ SmoothPeriodic.ckSeminorm hL.out n h :=
              (SmoothPeriodic.norm_iteratedDeriv_le_derivSeminorm hL.out (j - i) h u).trans
                (SmoothPeriodic.derivSeminorm_le_ckSeminorm hL.out hji h)
            exact mul_le_mul_of_nonneg_left hd_le (by positivity)
        _ = C * SmoothPeriodic.ckSeminorm hL.out n h := by rw [← Finset.sum_mul]
  { toLinearEquiv := LinearEquiv.ofLinearMap toLin invLin
      (LinearMap.ext hright) (LinearMap.ext hleft)
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv }

@[simp, grind =]
theorem isotypicEquivPeriodic_apply (M : ModulatedLCA G) {γ : G} [Fact (M.logNorm γ ≠ 0)]
    (χ : PontryaginDual G) (f : isotypicSubspace M γ χ) (u : ℝ) :
    isotypicEquivPeriodic M χ f u =
      Complex.exp (Complex.I * ((twistRate M γ χ * u : ℝ) : ℂ)) * f.1 (M.expSection u) := rfl

/-- The sign index `signIndex M γ m : ℤ` equal to `m` if `0 < log|γ|_G` and `-m` if `log|γ|_G < 0`.
-/
noncomputable def signIndex (M : ModulatedLCA G) (γ : G) (m : ℤ) : ℤ :=
  if 0 < M.logNorm γ then m else -m

theorem signIndex_def (M : ModulatedLCA G) (γ : G) (m : ℤ) :
    signIndex M γ m = if 0 < M.logNorm γ then m else -m := rfl

/-- `signIndex M γ` is an involution on `ℤ` (`signIndexEquiv : ℤ ≃ ℤ`). -/
noncomputable def signIndexEquiv (M : ModulatedLCA G) (γ : G) : ℤ ≃ ℤ where
  toFun := signIndex M γ
  invFun := signIndex M γ
  left_inv m := by
    dsimp only [signIndex]
    split_ifs <;> simp
  right_inv m := by
    dsimp only [signIndex]
    split_ifs <;> simp

@[simp, grind =]
theorem signIndexEquiv_apply (M : ModulatedLCA G) (γ : G) (m : ℤ) :
    signIndexEquiv M γ m = signIndex M γ m := rfl

/-- Under `isotypicEquivPeriodic M χ`, the character `fiberCharElem M hγ.out χ m` maps precisely to
`SmoothPeriodic.fourierMode |M.logNorm γ| (signIndex M γ m)`. -/
theorem isotypicEquivPeriodic_fiberCharElem (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (m : ℤ) :
    isotypicEquivPeriodic M χ (fiberCharElem M hγ.out χ m) =
      SmoothPeriodic.fourierMode |M.logNorm γ| (signIndex M γ m) := by
  refine DFunLike.ext _ _ fun u ↦ ?_
  rw [isotypicEquivPeriodic_apply, coe_fiberCharElem, M.fiberCharacter_apply,
    chi_expSection_eq, M.logNorm_expSection, SmoothPeriodic.fourierMode_apply]
  rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  dsimp only [twistRate, signIndex]
  rcases lt_or_gt_of_ne hγ.out with hneg | hpos
  · rw [abs_of_neg hneg]
    split_ifs with hlt
    · exact absurd hlt (not_lt.mpr hneg.le)
    · have hne : (M.logNorm γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.out
      push_cast; field_simp [hne]; ring
  · rw [abs_of_pos hpos]
    split_ifs with hlt
    · have hne : (M.logNorm γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.out
      push_cast; field_simp [hne]; ring
    · exact absurd hpos hlt

end SmoothPeriodicModulated

end SmoothPeriodicIsotypic

end PeriodicSchauder.Monogenic
