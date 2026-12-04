module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_6.ExpDecaySmooth
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

/-!
# $\mathbb{R}_{>0}$-Transport, Exponential Shifts, and Modulated LCA Groups

This module transports the spaces $\mathcal{D}(\mathbb{R}, \mathbb{C})$ and
$\mathcal{S}_I(\mathbb{R})$ along the topological group isomorphism
$\exp \colon \mathbb{R} \simeqₜ \mathbb{R}_{>0}$ (`ℝ≥0ˣ`), proves the exponential shift
equivalences and multiplicative twist maps $|\cdot|_{\mathbb{R}_{>0}}^a$ on
$\mathcal{D}(\mathbb{R}_{>0})$ and $\mathcal{S}_I(\mathbb{R}_{>0})$, establishes the density of
$j_{\mathbb{R}_{>0}} \colon \mathcal{D}(\mathbb{R}_{>0}) \hookrightarrow
\mathcal{S}_I(\mathbb{R}_{>0})$, and defines $\mathbb{R}_{>0}$-modulated locally compact
Hausdorff abelian groups together with concrete instances on $\mathbb{R}_{>0}$,
$K \times \mathbb{R}_{>0}$ (e.g. $S^1 \times \mathbb{R}_{>0}$), and the idele class group
$C_K = \mathbb{I}_K / K^\times$ of a number field $K$.

## Main declarations

- `SchwartzBruhat.expPosHomeo`: homeomorphism $\exp \colon \mathbb{R} \simeqₜ \mathbb{R}_{>0}$
  (`ℝ≥0ˣ`) converting addition to multiplication (`expPosHomeo_add`, `expPosHomeo_symm_mul`),
  giving `secondCountableTopology_nnrealUnits` (and scoped `SecondCountableTopology ℝ≥0ˣ`).
- `SchwartzBruhat.ExpSchwartz.expShiftCLE`, `SchwartzBruhat.ExpSchwartz.restrictCLM`,
  `SchwartzBruhat.ExpSchwartz.testFunctionExpMulCLM`: exponential shift equivalences and
  continuous exponential multiplication on $\mathcal{D}(\mathbb{R}, \mathbb{C})$.
- `SchwartzBruhat.TestFunctionPos` and `SchwartzBruhat.ExpSchwartzPos`: smooth compactly supported
  functions $\mathcal{D}(\mathbb{R}_{>0})$ and $I$-exponentially decaying Schwartz functions
  $\mathcal{S}_I(\mathbb{R}_{>0})$ on $\mathbb{R}_{>0} = \mathbb{R}_{\ge 0}^\times$, with
  genuine function evaluation on `ℝ≥0ˣ`, multiplicative twists $T_a(\phi)(t) = t^a \phi(t)$,
  projective topology characterization, continuous injective inclusion
  `ofTestFunctionPosCLM : TestFunctionPos →L[ℂ] ExpSchwartzPos I`, and density
  `denseRange_ofTestFunctionPosCLM`.
- `SchwartzBruhat.ModulatedLCAGroup`: a second-countable locally compact Hausdorff abelian
  topological group $G$ equipped with a continuous proper surjective modulus
  `modulus : G →ₜ* ℝ≥0ˣ` and a continuous homomorphic section `sectionHom : ℝ≥0ˣ →ₜ* G`, yielding
  the canonical splitting `splitEquiv : G ≃ₜ* ker(modulus) × ℝ≥0ˣ` with compact kernel
  `compactSpace_kernel`.
- Concrete modulated group constructions: `modulatedLCAGroupPosReal` ($\mathbb{R}_{>0}$),
  `modulatedLCAGroupCompactProd` ($K \times \mathbb{R}_{>0}$ for any second-countable compact
  Hausdorff abelian group $K$), and `modulatedIdeleClassGroup` (on
  `NumberField.IdeleClassGroup (𝓞 K) K`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ContDiff Distributions NNReal NumberField SchwartzMap Topology

namespace SchwartzBruhat

/-! ### Exponential shift and restriction on $\mathcal{S}_I(\mathbb{R})$ -/

namespace ExpSchwartz

private lemma contDiff_exp_mul_complex (a : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ ↦ ((Real.exp (a * y) : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

variable {I J : Set ℝ}

/-- Restriction map $\mathcal{S}_I(\mathbb{R}) \toL[\mathbb{C}] \mathcal{S}_J(\mathbb{R})$ for
$J \subseteq I$. -/
def restrictCLM (hJI : J ⊆ I) : ExpSchwartz I →L[ℂ] ExpSchwartz J :=
  let L : ExpSchwartz I →ₗ[ℂ] ExpSchwartz J :=
    { toFun := fun f ↦
        { toFun := f
          smooth' := f.smooth
          decay' := fun a ha ↦ f.decay (hJI ha) }
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms L
        fun ⟨⟨a, ha⟩, n, k⟩ ↦ ⟨{(⟨a, hJI ha⟩, n, k)}, 1, fun f ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]
      exact le_rfl }

@[simp]
theorem restrictCLM_apply (hJI : J ⊆ I) (f : ExpSchwartz I) (x : ℝ) :
    restrictCLM hJI f x = f x := rfl

/-- Pointwise multiplication by $e^{c x}$ sends $\mathcal{S}_I(\mathbb{R})$ continuously into
$\mathcal{S}_{\{b \mid b + c \in I\}}(\mathbb{R})$. -/
def expMulCLM (c : ℝ) (I : Set ℝ) :
    ExpSchwartz I →L[ℂ] ExpSchwartz {b : ℝ | b + c ∈ I} :=
  let J : Set ℝ := {b : ℝ | b + c ∈ I}
  let toExp (f : ExpSchwartz I) : ExpSchwartz J :=
    { toFun := fun x ↦ ((Real.exp (c * x) : ℝ) : ℂ) * f x
      smooth' := by exact (contDiff_exp_mul_complex c).mul f.smooth
      decay' := fun b hb n k ↦ by
        refine ⟨∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * |c| ^ (k - r) * seminorm ⟨b + c, hb⟩ n r f, fun x ↦ ?_⟩
        have hmul := iteratedDeriv_mul (n := k) (x := x)
          ((contDiff_exp_mul_complex c).contDiffAt.of_le (mod_cast le_top))
          (f.smooth.contDiffAt.of_le (mod_cast le_top))
        change ‖x‖ ^ n * (Real.exp (b * x) *
            ‖iteratedDeriv k ((fun y : ℝ ↦ ((Real.exp (c * y) : ℝ) : ℂ)) * (f : ℝ → ℂ)) x‖) ≤ _
        rw [hmul]
        calc ‖x‖ ^ n * (Real.exp (b * x) *
              ‖∑ i ∈ Finset.range (k + 1),
                (k.choose i : ℂ) *
                  iteratedDeriv i (fun y : ℝ ↦ ((Real.exp (c * y) : ℝ) : ℂ)) x *
                  iteratedDeriv (k - i) (f : ℝ → ℂ) x‖)
            ≤ ‖x‖ ^ n * (Real.exp (b * x) *
              ∑ i ∈ Finset.range (k + 1),
                ‖(k.choose i : ℂ) *
                  iteratedDeriv i (fun y : ℝ ↦ ((Real.exp (c * y) : ℝ) : ℂ)) x *
                  iteratedDeriv (k - i) (f : ℝ → ℂ) x‖) := by
              gcongr; exact norm_sum_le _ _
          _ = ∑ r ∈ Finset.range (k + 1),
                (k.choose r : ℝ) * |c| ^ (k - r) *
                  (‖x‖ ^ n * (Real.exp ((b + c) * x) * ‖iteratedDeriv r (f : ℝ → ℂ) x‖)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              have h1 : k + 1 - 1 - r = k - r := by omega
              have h2 : k - (k - r) = r := Nat.sub_sub_self hrle
              rw [h1, h2, Nat.choose_symm hrle, iteratedDeriv_exp_mul, norm_mul, norm_mul,
                norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
                add_mul, Real.exp_add]
              ring
          _ ≤ ∑ r ∈ Finset.range (k + 1),
                (k.choose r : ℝ) * |c| ^ (k - r) * seminorm ⟨b + c, hb⟩ n r f := by
              refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact le_seminorm ⟨b + c, hb⟩ n r f x }
  let L : ExpSchwartz I →ₗ[ℂ] ExpSchwartz J :=
    { toFun := toExp
      map_add' := fun f g ↦ by
        ext x
        change ((Real.exp (c * x) : ℝ) : ℂ) * (f x + g x) =
          ((Real.exp (c * x) : ℝ) : ℂ) * f x + ((Real.exp (c * x) : ℝ) : ℂ) * g x
        ring
      map_smul' := fun z f ↦ by
        ext x
        change ((Real.exp (c * x) : ℝ) : ℂ) * (z * f x) =
          z * (((Real.exp (c * x) : ℝ) : ℂ) * f x)
        ring }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms L
        fun ⟨⟨b, hb⟩, n, k⟩ ↦ ?_
      classical
      let idx : ℕ → I × ℕ × ℕ := fun r ↦ (⟨b + c, hb⟩, n, r)
      let s : Finset (I × ℕ × ℕ) := (Finset.range (k + 1)).image idx
      let C : ℝ≥0 := ⟨∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * |c| ^ (k - r),
        Finset.sum_nonneg fun _ _ ↦ by positivity⟩
      refine ⟨s, C, fun f ↦ ?_⟩
      change seminorm ⟨b, hb⟩ n k (toExp f) ≤ (C : ℝ) * (s.sup (seminormFamily I)) f
      refine seminorm_le_bound ⟨b, hb⟩ n k _ fun x ↦ ?_
      have hmul := iteratedDeriv_mul (n := k) (x := x)
        ((contDiff_exp_mul_complex c).contDiffAt.of_le (mod_cast le_top))
        (f.smooth.contDiffAt.of_le (mod_cast le_top))
      change ‖x‖ ^ n * (Real.exp (b * x) *
          ‖iteratedDeriv k ((fun y : ℝ ↦ ((Real.exp (c * y) : ℝ) : ℂ)) * (f : ℝ → ℂ)) x‖) ≤ _
      rw [hmul]
      calc ‖x‖ ^ n * (Real.exp (b * x) *
            ‖∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℂ) *
                iteratedDeriv i (fun y : ℝ ↦ ((Real.exp (c * y) : ℝ) : ℂ)) x *
                iteratedDeriv (k - i) (f : ℝ → ℂ) x‖)
          ≤ ‖x‖ ^ n * (Real.exp (b * x) *
            ∑ i ∈ Finset.range (k + 1),
              ‖(k.choose i : ℂ) *
                iteratedDeriv i (fun y : ℝ ↦ ((Real.exp (c * y) : ℝ) : ℂ)) x *
                iteratedDeriv (k - i) (f : ℝ → ℂ) x‖) := by
            gcongr; exact norm_sum_le _ _
        _ = ∑ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * |c| ^ (k - r) *
                (‖x‖ ^ n * (Real.exp ((b + c) * x) * ‖iteratedDeriv r (f : ℝ → ℂ) x‖)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have h1 : k + 1 - 1 - r = k - r := by omega
            have h2 : k - (k - r) = r := Nat.sub_sub_self hrle
            rw [h1, h2, Nat.choose_symm hrle, iteratedDeriv_exp_mul, norm_mul, norm_mul,
              norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
              add_mul, Real.exp_add]
            ring
        _ ≤ ∑ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * |c| ^ (k - r) * (s.sup (seminormFamily I)) f := by
            refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hmem : idx r ∈ s := Finset.mem_image.mpr ⟨r, hr, rfl⟩
            exact (le_seminorm ⟨b + c, hb⟩ n r f x).trans
              (Seminorm.le_def.mp (Finset.le_sup (f := seminormFamily I) hmem) f)
        _ = (C : ℝ) * (s.sup (seminormFamily I)) f := by rw [← Finset.sum_mul]; rfl }

@[simp]
theorem expMulCLM_apply (c : ℝ) (I : Set ℝ) (f : ExpSchwartz I) (x : ℝ) :
    expMulCLM c I f x = ((Real.exp (c * x) : ℝ) : ℂ) * f x := rfl

/-- Multiplication by $e^{c x}$ is a continuous linear equivalence
$\mathcal{S}_I(\mathbb{R}) \simeqL[\mathbb{C}] \mathcal{S}_{\{b \mid b + c \in I\}}(\mathbb{R})$.
-/
def expShiftCLE (c : ℝ) (I : Set ℝ) :
    ExpSchwartz I ≃L[ℂ] ExpSchwartz {b : ℝ | b + c ∈ I} :=
  let hsub : I ⊆ {b : ℝ | b + (-c) ∈ {d : ℝ | d + c ∈ I}} := fun a ha ↦ by
    change (a + (-c)) + c ∈ I
    simpa using ha
  let invMap : ExpSchwartz {b : ℝ | b + c ∈ I} →L[ℂ] ExpSchwartz I :=
    (restrictCLM hsub).comp (expMulCLM (-c) {b : ℝ | b + c ∈ I})
  { toLinearMap := (expMulCLM c I).toLinearMap
    invFun := invMap
    left_inv := fun f ↦ by
      ext x
      change ((Real.exp ((-c) * x) : ℝ) : ℂ) * (((Real.exp (c * x) : ℝ) : ℂ) * f x) = f x
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      simp
    right_inv := fun f ↦ by
      ext x
      change ((Real.exp (c * x) : ℝ) : ℂ) * (((Real.exp ((-c) * x) : ℝ) : ℂ) * f x) = f x
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      simp
    continuous_toFun := (expMulCLM c I).continuous
    continuous_invFun := invMap.continuous }

@[simp]
theorem expShiftCLE_apply (c : ℝ) (I : Set ℝ) (f : ExpSchwartz I) (x : ℝ) :
    expShiftCLE c I f x = ((Real.exp (c * x) : ℝ) : ℂ) * f x := rfl

@[simp]
theorem expShiftCLE_symm_apply (c : ℝ) (I : Set ℝ) (f : ExpSchwartz {b : ℝ | b + c ∈ I}) (x : ℝ) :
    (expShiftCLE c I).symm f x = ((Real.exp ((-c) * x) : ℝ) : ℂ) * f x := rfl

/-- Multiplication by the smooth function $x \mapsto e^{c x}$ is a continuous linear map on
$\mathcal{D}(\mathbb{R}, \mathbb{C})$. -/
def testFunctionExpMulCLM (c : ℝ) :
    𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ) →L[ℂ] 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ) :=
  let mkMul (f : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)) :
      𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ) :=
    { toFun := fun x ↦ ((Real.exp (c * x) : ℝ) : ℂ) * f x
      contDiff' := by exact (contDiff_exp_mul_complex c).mul f.contDiff
      hasCompactSupport' := f.hasCompactSupport.mul_left
      tsupport_subset' := subset_univ _ }
  let onK (K : TopologicalSpace.Compacts ℝ) :
      𝓓_{K}(ℝ, ℂ) →L[ℂ] 𝓓_{K}(ℝ, ℂ) :=
    let L : 𝓓_{K}(ℝ, ℂ) →ₗ[ℂ] 𝓓_{K}(ℝ, ℂ) :=
      { toFun := fun f ↦
          { toFun := fun x ↦ ((Real.exp (c * x) : ℝ) : ℂ) * f x
            contDiff' := by exact (contDiff_exp_mul_complex c).mul f.contDiff
            zero_on_compl' := fun x hx ↦ by
              change ((Real.exp (c * x) : ℝ) : ℂ) * f x = 0
              have hfx : f x = 0 := f.zero_on_compl hx
              rw [hfx, mul_zero] }
        map_add' := fun f g ↦ by
          ext x
          change ((Real.exp (c * x) : ℝ) : ℂ) * (f x + g x) =
            ((Real.exp (c * x) : ℝ) : ℂ) * f x + ((Real.exp (c * x) : ℝ) : ℂ) * g x
          ring
        map_smul' := fun z f ↦ by
          ext x
          change ((Real.exp (c * x) : ℝ) : ℂ) * (z * f x) =
            z * (((Real.exp (c * x) : ℝ) : ℂ) * f x)
          ring }
    { toLinearMap := L
      cont := by
        refine WithSeminorms.continuous_of_isBounded
          (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K)
          (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K) L fun k ↦ ?_
        obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, ∀ x ∈ (K : Set ℝ), Real.exp (c * x) ≤ (M : ℝ) := by
          rcases (K : Set ℝ).eq_empty_or_nonempty with hK | hK
          · exact ⟨0, fun x hx ↦ by simp [hK] at hx⟩
          · have hc : Continuous (fun x : ℝ ↦ Real.exp (c * x)) :=
              Real.continuous_exp.comp (continuous_const.mul continuous_id)
            obtain ⟨x₀, _, hx₀⟩ := K.isCompact.exists_isMaxOn hK hc.continuousOn
            exact ⟨⟨Real.exp (c * x₀), (Real.exp_pos _).le⟩, fun x hx ↦ hx₀ hx⟩
        let C : ℝ≥0 := ⟨∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * |c| ^ (k - r) * (M : ℝ),
          Finset.sum_nonneg fun _ _ ↦ by positivity⟩
        refine ⟨Finset.range (k + 1), C, fun f ↦ ?_⟩
        change ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K k (L f) ≤
          (C : ℝ) * ((Finset.range (k + 1)).sup
            (ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K)) f
        rw [ContDiffMapSupportedIn.seminorm_le_iff ℂ (mul_nonneg C.coe_nonneg (apply_nonneg _ f))]
        intro _ x hx
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        have hmul := iteratedDeriv_mul (n := k) (x := x)
          ((contDiff_exp_mul_complex c).contDiffAt.of_le (mod_cast le_top))
          (f.contDiff.contDiffAt.of_le (mod_cast le_top))
        change ‖iteratedDeriv k ((fun y : ℝ ↦ ((Real.exp (c * y) : ℝ) : ℂ)) * (f : ℝ → ℂ)) x‖ ≤ _
        rw [hmul]
        calc ‖∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℂ) *
                iteratedDeriv i (fun y : ℝ ↦ ((Real.exp (c * y) : ℝ) : ℂ)) x *
                iteratedDeriv (k - i) (f : ℝ → ℂ) x‖
            ≤ ∑ i ∈ Finset.range (k + 1),
                ‖(k.choose i : ℂ) *
                  iteratedDeriv i (fun y : ℝ ↦ ((Real.exp (c * y) : ℝ) : ℂ)) x *
                  iteratedDeriv (k - i) (f : ℝ → ℂ) x‖ := norm_sum_le _ _
          _ = ∑ j ∈ Finset.range (k + 1),
                (k.choose j : ℝ) * |c| ^ (k - j) * Real.exp (c * x) *
                  ‖iteratedDeriv j (f : ℝ → ℂ) x‖ := by
              rw [← Finset.sum_range_reflect]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have h1 : k + 1 - 1 - j = k - j := by omega
              have h2 : k - (k - j) = j := Nat.sub_sub_self hjle
              rw [h1, h2, Nat.choose_symm hjle, iteratedDeriv_exp_mul, norm_mul, norm_mul,
                norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
              ring
          _ ≤ ∑ j ∈ Finset.range (k + 1),
                (k.choose j : ℝ) * |c| ^ (k - j) * (M : ℝ) *
                  ((Finset.range (k + 1)).sup
                    (ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K)) f := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hnorm : ‖iteratedDeriv j (f : ℝ → ℂ) x‖ ≤
                  ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K j f := by
                rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
                exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ
                  (f := f) (x := x)
              have hsup : ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K j f ≤
                  ((Finset.range (k + 1)).sup
                    (ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K)) f :=
                Seminorm.le_def.mp
                  (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K) hj) f
              have hcoef : (k.choose j : ℝ) * |c| ^ (k - j) * Real.exp (c * x) ≤
                  (k.choose j : ℝ) * |c| ^ (k - j) * (M : ℝ) :=
                mul_le_mul_of_nonneg_left (hM x hx) (by positivity)
              exact mul_le_mul hcoef (hnorm.trans hsup) (norm_nonneg _) (by positivity)
          _ = (C : ℝ) * ((Finset.range (k + 1)).sup
                (ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K)) f := by
              rw [← Finset.sum_mul]; rfl }
  TestFunction.limitCLM ℂ mkMul
    (fun K hK ↦ (TestFunction.ofSupportedInCLM ℂ hK).comp (onK K))
    (fun _ _ _ ↦ rfl)

@[simp]
theorem testFunctionExpMulCLM_apply (c : ℝ) (f : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)) (x : ℝ) :
    testFunctionExpMulCLM c f x = ((Real.exp (c * x) : ℝ) : ℂ) * f x := rfl

end ExpSchwartz

/-! ### Transport to $\mathbb{R}_{>0} = \mathbb{R}_{\ge 0}^\times$ via $\exp$ -/

/-- Homeomorphism $\exp \colon \mathbb{R} \simeqₜ \mathbb{R}_{>0}$ (`ℝ≥0ˣ`), with inverse
$t \mapsto \log(t : \mathbb{R})$. -/
def expPosHomeo : ℝ ≃ₜ ℝ≥0ˣ where
  toFun x := Units.mk0 (⟨Real.exp x, (Real.exp_pos x).le⟩ : ℝ≥0)
    (fun h ↦ (Real.exp_pos x).ne' (congrArg Subtype.val h))
  invFun t := Real.log (t : ℝ)
  left_inv x := by
    change Real.log (Real.exp x) = x
    exact Real.log_exp x
  right_inv t := by
    apply Units.ext
    apply Subtype.ext
    change Real.exp (Real.log (t : ℝ)) = (t : ℝ)
    exact Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt t))
  continuous_toFun := by
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · change Continuous (fun x : ℝ ↦ (⟨Real.exp x, (Real.exp_pos x).le⟩ : ℝ≥0))
      exact Continuous.subtype_mk Real.continuous_exp _
    · have hcont : Continuous (fun x : ℝ ↦ (⟨Real.exp (-x), (Real.exp_pos (-x)).le⟩ : ℝ≥0)) :=
        Continuous.subtype_mk (Real.continuous_exp.comp continuous_neg) _
      refine hcont.congr fun x ↦ ?_
      apply NNReal.eq
      change Real.exp (-x) = (Real.exp x)⁻¹
      exact Real.exp_neg x
  continuous_invFun := by
    refine Real.continuousOn_log.comp_continuous (NNReal.continuous_coe.comp Units.continuous_val)
      fun t ↦ ?_
    exact ne_of_gt (NNReal.coe_pos.mpr (Units.zero_lt t))

@[simp]
theorem coe_expPosHomeo (x : ℝ) : ((expPosHomeo x : ℝ≥0) : ℝ) = Real.exp x := rfl

@[simp]
theorem expPosHomeo_symm_apply (t : ℝ≥0ˣ) : expPosHomeo.symm t = Real.log (t : ℝ) := rfl

/-- The exponential homeomorphism $\exp \colon \mathbb{R} \simeqₜ \mathbb{R}_{>0}$ converts
addition to multiplication. -/
theorem expPosHomeo_add (x y : ℝ) : expPosHomeo (x + y) = expPosHomeo x * expPosHomeo y := by
  apply Units.ext
  apply Subtype.ext
  change Real.exp (x + y) = Real.exp x * Real.exp y
  exact Real.exp_add x y

/-- The logarithm homeomorphism $\log \colon \mathbb{R}_{>0} \simeqₜ \mathbb{R}$ converts
multiplication to addition. -/
theorem expPosHomeo_symm_mul (s t : ℝ≥0ˣ) :
    expPosHomeo.symm (s * t) = expPosHomeo.symm s + expPosHomeo.symm t := by
  change Real.log ((s : ℝ) * (t : ℝ)) = Real.log (s : ℝ) + Real.log (t : ℝ)
  exact Real.log_mul (ne_of_gt (NNReal.coe_pos.mpr (Units.zero_lt s)))
    (ne_of_gt (NNReal.coe_pos.mpr (Units.zero_lt t)))

/-- $\mathbb{R}_{>0} = \mathbb{R}_{\ge 0}^\times$ is second-countable via
$\exp \colon \mathbb{R} \simeqₜ \mathbb{R}_{>0}$. -/
theorem secondCountableTopology_nnrealUnits : SecondCountableTopology ℝ≥0ˣ :=
  expPosHomeo.symm.isEmbedding.secondCountableTopology

/-- Scoped `SecondCountableTopology ℝ≥0ˣ` instance enabled via `open scoped SchwartzBruhat`. -/
scoped instance instSecondCountableTopologyNNRealUnits : SecondCountableTopology ℝ≥0ˣ :=
  secondCountableTopology_nnrealUnits

/-- The space $\mathcal{D}(\mathbb{R}_{>0})$ of smooth compactly supported functions on
$\mathbb{R}_{>0} = \mathbb{R}_{\ge 0}^\times$, transported from
$\mathcal{D}(\mathbb{R}, \mathbb{C})$ via $\exp \colon \mathbb{R} \simeqₜ \mathbb{R}_{>0}$,
with genuine evaluation on $\mathbb{R}_{>0}$. -/
structure TestFunctionPos where
  /-- Underlying test function on $\mathbb{R}$ obtained by pulling back along $\exp$. -/
  pullbackExp : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)

namespace TestFunctionPos

/-- Function-like coercion evaluating $f \in \mathcal{D}(\mathbb{R}_{>0})$ at $t \in
\mathbb{R}_{>0}$. -/
instance instFunLike : FunLike TestFunctionPos ℝ≥0ˣ ℂ where
  coe f t := f.pullbackExp (expPosHomeo.symm t)
  coe_injective f g h := by
    cases f with | mk f =>
    cases g with | mk g =>
    congr 1
    ext x
    have hx := congr_fun h (expPosHomeo x)
    simpa [expPosHomeo.symm_apply_apply] using hx

@[ext]
theorem ext {f g : TestFunctionPos} (h : ∀ t : ℝ≥0ˣ, f t = g t) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_mk (f : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)) (t : ℝ≥0ˣ) :
    (mk f : TestFunctionPos) t = f (Real.log (t : ℝ)) := by
  change f (expPosHomeo.symm t) = f (Real.log (t : ℝ))
  rw [expPosHomeo_symm_apply]

@[simp]
theorem pullbackExp_apply (f : TestFunctionPos) (x : ℝ) :
    f.pullbackExp x = f (expPosHomeo x) := by
  change f.pullbackExp x = f.pullbackExp (expPosHomeo.symm (expPosHomeo x))
  rw [expPosHomeo.symm_apply_apply]

/-- Underlying bijection `TestFunctionPos ≃ 𝓓(ℝ, ℂ)`. -/
def toEquiv : TestFunctionPos ≃ 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ) :=
  ⟨pullbackExp, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure transported from $\mathcal{D}(\mathbb{R}, \mathbb{C})$. -/
instance instAddCommGroup : AddCommGroup TestFunctionPos := toEquiv.addCommGroup

/-- Underlying additive equivalence `TestFunctionPos ≃+ 𝓓(ℝ, ℂ)`. -/
def toAddEquiv : TestFunctionPos ≃+ 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ) :=
  { toEquiv with map_add' := fun _ _ ↦ rfl }

/-- Complex vector space structure transported from $\mathcal{D}(\mathbb{R}, \mathbb{C})$. -/
instance instModuleComplex : Module ℂ TestFunctionPos := toAddEquiv.module ℂ

/-- Real scalar action restricted from the complex module structure. -/
instance instModuleReal : Module ℝ TestFunctionPos :=
  Module.compHom TestFunctionPos (algebraMap ℝ ℂ)

/-- Real/complex scalar tower compatibility on `TestFunctionPos`. -/
instance instIsScalarTowerReal : IsScalarTower ℝ ℂ TestFunctionPos :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Locally convex inductive-limit topology transported along $\exp$ pullback. -/
instance instTopologicalSpace : TopologicalSpace TestFunctionPos :=
  TopologicalSpace.induced pullbackExp inferInstance

/-- Continuous linear equivalence $\mathcal{D}(\mathbb{R}_{>0}) \simeqL[\mathbb{C}]
\mathcal{D}(\mathbb{R}, \mathbb{C})$ given by pullback along $\exp$. -/
def expCLE : TestFunctionPos ≃L[ℂ] 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ) where
  toFun := pullbackExp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp] theorem expCLE_apply (f : TestFunctionPos) (x : ℝ) :
    expCLE f x = f (expPosHomeo x) := pullbackExp_apply f x

@[simp] theorem expCLE_symm_apply (f : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)) (t : ℝ≥0ˣ) :
    expCLE.symm f t = f (Real.log (t : ℝ)) := coe_mk f t

/-- Addition on `TestFunctionPos` is jointly continuous. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup TestFunctionPos :=
  isTopologicalAddGroup_induced expCLE.toLinearMap

/-- Real scalar multiplication on `TestFunctionPos` is jointly continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ TestFunctionPos :=
  continuousSMul_induced (expCLE.toLinearMap.restrictScalars ℝ)

/-- `TestFunctionPos` is a locally convex real vector space. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ TestFunctionPos :=
  .induced (expCLE.toLinearMap.restrictScalars ℝ)

/-- Complex scalar multiplication on `TestFunctionPos` is jointly continuous. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ TestFunctionPos := by
  let mulID : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ) →L[ℂ] 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ) :=
    TestFunction.limitCLM ℂ (fun f ↦ Complex.I • f)
      (fun K hK ↦ (TestFunction.ofSupportedInCLM ℂ hK).comp
        (Complex.I • ContinuousLinearMap.id ℂ 𝓓_{K}(ℝ, ℂ)))
      (fun _ _ _ ↦ rfl)
  let mulI : TestFunctionPos →L[ℂ] TestFunctionPos :=
    expCLE.symm.toContinuousLinearMap.comp (mulID.comp expCLE.toContinuousLinearMap)
  refine ⟨?_⟩
  have hreal (r : ℝ) (u : TestFunctionPos) : (r : ℂ) • u = r • u := by
    rw [← algebraMap_smul ℂ r u]; rfl
  have hdecomp : (fun p : ℂ × TestFunctionPos ↦ p.1 • p.2) =
      fun p ↦ p.1.re • p.2 + p.1.im • mulI p.2 := by
    funext ⟨c, u⟩
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    calc c • u = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • u := by rw [← hc]
      _ = (c.re : ℂ) • u + ((c.im : ℂ) * Complex.I) • u := add_smul _ _ _
      _ = c.re • u + c.im • mulI u := by
        rw [hreal, mul_smul, hreal]
        rfl
  rw [hdecomp]
  exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((Complex.continuous_im.comp continuous_fst).smul (mulI.continuous.comp continuous_snd))

/-- `TestFunctionPos` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space TestFunctionPos :=
  T2Space.of_injective_continuous expCLE.injective expCLE.continuous

/-- Every element of $\mathcal{D}(\mathbb{R}_{>0})$ is continuous on $\mathbb{R}_{>0}$. -/
theorem continuous (f : TestFunctionPos) : Continuous (f : ℝ≥0ˣ → ℂ) :=
  f.pullbackExp.continuous.comp expPosHomeo.symm.continuous

/-- Every element of $\mathcal{D}(\mathbb{R}_{>0})$ has compact support in $\mathbb{R}_{>0}$. -/
theorem hasCompactSupport (f : TestFunctionPos) : HasCompactSupport (f : ℝ≥0ˣ → ℂ) :=
  f.pullbackExp.hasCompactSupport.comp_homeomorph expPosHomeo.symm

/-- Multiplication by the smooth character $t \mapsto t^a$ ($a \in \mathbb{R}$) is a continuous
linear map on $\mathcal{D}(\mathbb{R}_{>0})$. -/
def mulRpowCLM (a : ℝ) : TestFunctionPos →L[ℂ] TestFunctionPos :=
  expCLE.symm.toContinuousLinearMap.comp
    ((ExpSchwartz.testFunctionExpMulCLM a).comp expCLE.toContinuousLinearMap)

@[simp]
theorem mulRpowCLM_apply (a : ℝ) (f : TestFunctionPos) (t : ℝ≥0ˣ) :
    mulRpowCLM a f t = (((t : ℝ) ^ a : ℝ) : ℂ) * f t := by
  change ((Real.exp (a * Real.log (t : ℝ)) : ℝ) : ℂ) * f.pullbackExp (Real.log (t : ℝ)) = _
  rw [mul_comm a, ← Real.rpow_def_of_pos (NNReal.coe_pos.mpr (Units.zero_lt t))]
  rfl

end TestFunctionPos

/-- The space $\mathcal{S}_I(\mathbb{R}_{>0})$ of $I$-exponentially decaying Schwartz functions on
$\mathbb{R}_{>0} = \mathbb{R}_{\ge 0}^\times$, transported from `ExpSchwartz I` via
$\exp \colon \mathbb{R} \simeqₜ \mathbb{R}_{>0}$, with genuine function evaluation on
$\mathbb{R}_{>0}$. -/
structure ExpSchwartzPos (I : Set ℝ) where
  /-- Underlying function in $\mathcal{S}_I(\mathbb{R})$ obtained by pulling back along $\exp$. -/
  pullbackExp : ExpSchwartz I

namespace ExpSchwartzPos

variable {I J : Set ℝ}

/-- Function-like coercion evaluating $f \in \mathcal{S}_I(\mathbb{R}_{>0})$ at $t \in
\mathbb{R}_{>0}$. -/
instance instFunLike : FunLike (ExpSchwartzPos I) ℝ≥0ˣ ℂ where
  coe f t := f.pullbackExp (expPosHomeo.symm t)
  coe_injective f g h := by
    cases f with | mk f =>
    cases g with | mk g =>
    congr 1
    ext x
    have hx := congr_fun h (expPosHomeo x)
    simpa [expPosHomeo.symm_apply_apply] using hx

@[ext]
theorem ext {f g : ExpSchwartzPos I} (h : ∀ t : ℝ≥0ˣ, f t = g t) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_mk (f : ExpSchwartz I) (t : ℝ≥0ˣ) :
    (mk f : ExpSchwartzPos I) t = f (Real.log (t : ℝ)) := by
  change f (expPosHomeo.symm t) = f (Real.log (t : ℝ))
  rw [expPosHomeo_symm_apply]

@[simp]
theorem pullbackExp_apply (f : ExpSchwartzPos I) (x : ℝ) :
    f.pullbackExp x = f (expPosHomeo x) := by
  change f.pullbackExp x = f.pullbackExp (expPosHomeo.symm (expPosHomeo x))
  rw [expPosHomeo.symm_apply_apply]

/-- Underlying bijection `ExpSchwartzPos I ≃ ExpSchwartz I`. -/
def toEquiv (I : Set ℝ) : ExpSchwartzPos I ≃ ExpSchwartz I :=
  ⟨pullbackExp, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure transported from `ExpSchwartz I`. -/
instance instAddCommGroup : AddCommGroup (ExpSchwartzPos I) := (toEquiv I).addCommGroup

/-- Underlying additive equivalence `ExpSchwartzPos I ≃+ ExpSchwartz I`. -/
def toAddEquiv (I : Set ℝ) : ExpSchwartzPos I ≃+ ExpSchwartz I :=
  { toEquiv I with map_add' := fun _ _ ↦ rfl }

/-- Complex vector space structure transported from `ExpSchwartz I`. -/
instance instModuleComplex : Module ℂ (ExpSchwartzPos I) := (toAddEquiv I).module ℂ

/-- Real scalar action restricted from the complex module structure. -/
instance instModuleReal : Module ℝ (ExpSchwartzPos I) :=
  Module.compHom (ExpSchwartzPos I) (algebraMap ℝ ℂ)

/-- Real/complex scalar tower compatibility on `ExpSchwartzPos I`. -/
instance instIsScalarTowerReal : IsScalarTower ℝ ℂ (ExpSchwartzPos I) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Locally convex topology transported from `ExpSchwartz I` along $\exp$. -/
instance instTopologicalSpace : TopologicalSpace (ExpSchwartzPos I) :=
  TopologicalSpace.induced pullbackExp inferInstance

/-- Continuous linear equivalence $\mathcal{S}_I(\mathbb{R}_{>0}) \simeqL[\mathbb{C}]
\mathcal{S}_I(\mathbb{R})$ given by pullback along $\exp$. -/
def expCLE (I : Set ℝ) : ExpSchwartzPos I ≃L[ℂ] ExpSchwartz I where
  toFun := pullbackExp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp] theorem expCLE_apply (f : ExpSchwartzPos I) (x : ℝ) :
    expCLE I f x = f (expPosHomeo x) := pullbackExp_apply f x

@[simp] theorem expCLE_symm_apply (f : ExpSchwartz I) (t : ℝ≥0ˣ) :
    (expCLE I).symm f t = f (Real.log (t : ℝ)) := coe_mk f t

/-- Addition on `ExpSchwartzPos I` is jointly continuous. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ExpSchwartzPos I) :=
  isTopologicalAddGroup_induced (expCLE I).toLinearMap

/-- Complex scalar multiplication on `ExpSchwartzPos I` is jointly continuous. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (ExpSchwartzPos I) :=
  continuousSMul_induced (expCLE I).toLinearMap

/-- Real scalar multiplication on `ExpSchwartzPos I` is jointly continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (ExpSchwartzPos I) :=
  IsScalarTower.continuousSMul ℂ

/-- `ExpSchwartzPos I` is a locally convex real vector space. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (ExpSchwartzPos I) :=
  .induced ((expCLE I).toLinearMap.restrictScalars ℝ)

/-- Generating seminorm family on `ExpSchwartzPos I`. -/
def seminormFamily (I : Set ℝ) : SeminormFamily ℂ (ExpSchwartzPos I) (I × ℕ × ℕ) :=
  (ExpSchwartz.seminormFamily I).comp (expCLE I).toLinearMap

/-- The topology of `ExpSchwartzPos I` is defined by `seminormFamily I`. -/
theorem withSeminorms : WithSeminorms (seminormFamily I) :=
  (expCLE I).toLinearMap.withSeminorms_induced ExpSchwartz.withSeminorms

/-- When $I$ is nonempty, `ExpSchwartzPos I` is Hausdorff (`T2Space`). -/
theorem t2Space_of_nonempty (hI : I.Nonempty) : T2Space (ExpSchwartzPos I) := by
  have : T2Space (ExpSchwartz I) := ExpSchwartz.t2Space_of_nonempty hI
  exact T2Space.of_injective_continuous (expCLE I).injective (expCLE I).continuous

/-- Exponential twist $T_a(\phi)(t) = t^a \phi(t)$ mapping $\mathcal{S}_I(\mathbb{R}_{>0})$
continuously into $\mathcal{S}(\mathbb{R}, \mathbb{C})$ (via $\exp$). -/
def twistCLM (a : I) : ExpSchwartzPos I →L[ℂ] 𝓢(ℝ, ℂ) :=
  (ExpSchwartz.twistCLM a).comp (expCLE I).toContinuousLinearMap

@[simp]
theorem twistCLM_apply (a : I) (f : ExpSchwartzPos I) (x : ℝ) :
    twistCLM a f x = ((Real.exp (a.1 * x) : ℝ) : ℂ) * f (expPosHomeo x) := by
  simp [twistCLM]

/-- **Projective topology on $\mathcal{S}_I(\mathbb{R}_{>0})$**: the topology of
`ExpSchwartzPos I` coincides with the initial topology induced by the twists $T_a$ ($a \in I$). -/
theorem topologicalSpace_eq_iInf_induced_twist :
    (inferInstance : TopologicalSpace (ExpSchwartzPos I)) =
      ⨅ a : I, TopologicalSpace.induced (twistCLM a) inferInstance := by
  change TopologicalSpace.induced pullbackExp ExpSchwartz.instTopologicalSpace = _
  rw [ExpSchwartz.topologicalSpace_eq_iInf_induced_twist, induced_iInf]
  refine iInf_congr fun a ↦ ?_
  rw [induced_compose]
  rfl

/-- Continuous injective inclusion $j_{\mathbb{R}_{>0}} : \mathcal{D}(\mathbb{R}_{>0})
\toL[\mathbb{C}] \mathcal{S}_I(\mathbb{R}_{>0})$. -/
def ofTestFunctionPosCLM (I : Set ℝ) : TestFunctionPos →L[ℂ] ExpSchwartzPos I :=
  (expCLE I).symm.toContinuousLinearMap.comp
    ((ExpSchwartz.ofTestFunctionCLM I).comp TestFunctionPos.expCLE.toContinuousLinearMap)

@[simp]
theorem ofTestFunctionPosCLM_apply (I : Set ℝ) (f : TestFunctionPos) (t : ℝ≥0ˣ) :
    ofTestFunctionPosCLM I f t = f t := rfl

/-- The inclusion `ofTestFunctionPosCLM I` is injective. -/
theorem ofTestFunctionPosCLM_injective (I : Set ℝ) :
    Function.Injective (ofTestFunctionPosCLM I) := fun f g h ↦ by
  ext t
  exact DFunLike.congr_fun h t

/-- **Lemma D.3.6.1 base case ($G = \mathbb{R}_{>0}$)**: $\mathcal{D}(\mathbb{R}_{>0})$ has
dense image in $\mathcal{S}_I(\mathbb{R}_{>0})$ under $j_{\mathbb{R}_{>0}}$ for every subset
$I \subseteq \mathbb{R}$. -/
theorem denseRange_ofTestFunctionPosCLM (I : Set ℝ) :
    DenseRange (ofTestFunctionPosCLM I) := by
  have h1 : DenseRange ((ExpSchwartz.ofTestFunctionCLM I).comp
      TestFunctionPos.expCLE.toContinuousLinearMap) := by
    have heq : Set.range ((ExpSchwartz.ofTestFunctionCLM I).comp
        TestFunctionPos.expCLE.toContinuousLinearMap) =
        Set.range (ExpSchwartz.ofTestFunctionCLM I) := by
      ext y
      constructor
      · rintro ⟨f, rfl⟩; exact ⟨TestFunctionPos.expCLE f, rfl⟩
      · rintro ⟨g, rfl⟩; exact ⟨TestFunctionPos.expCLE.symm g, by simp⟩
    rw [DenseRange, heq]
    exact ExpSchwartz.denseRange_ofTestFunctionCLM I
  exact (expCLE I).symm.surjective.denseRange.comp h1 (expCLE I).symm.continuous

end ExpSchwartzPos

/-! ### $\mathbb{R}_{>0}$-modulated locally compact Hausdorff abelian groups -/

/-- An **$\mathbb{R}_{>0}$-modulated locally compact Hausdorff abelian group** $(G, |\cdot|_G)$
is a second-countable locally compact Hausdorff abelian topological group equipped with a
continuous proper surjective modulus homomorphism `modulus : G →ₜ* ℝ≥0ˣ` admitting a continuous
homomorphic section `sectionHom : ℝ≥0ˣ →ₜ* G`. (Equivalently, the kernel $G_1 = \ker(|\cdot|_G)$
is compact and $G \simeqₜ* G_1 \times \mathbb{R}_{>0}$.) -/
structure ModulatedLCAGroup (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] where
  /-- Continuous modulus homomorphism $|\cdot|_G \colon G \to \mathbb{R}_{>0}$. -/
  modulus : G →ₜ* ℝ≥0ˣ
  /-- The modulus homomorphism is a proper map (in particular, its kernel $G_1$ is compact). -/
  isProperMap_modulus : IsProperMap modulus
  /-- Continuous homomorphic section $\tau \colon \mathbb{R}_{>0} \to G$ of `modulus`. -/
  sectionHom : ℝ≥0ˣ →ₜ* G
  /-- Right-inverse property $|\tau(t)|_G = t$ for all $t \in \mathbb{R}_{>0}$. -/
  modulus_sectionHom : ∀ t : ℝ≥0ˣ, modulus (sectionHom t) = t
  /-- Second-countability of the ambient topological group $G$. -/
  secondCountableTopology : SecondCountableTopology G := by infer_instance

namespace ModulatedLCAGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] (M : ModulatedLCAGroup G)

/-- The modulus homomorphism is surjective. -/
theorem modulus_surjective : Function.Surjective M.modulus :=
  fun t ↦ ⟨M.sectionHom t, M.modulus_sectionHom t⟩

/-- The norm-one subgroup $G_1 = \ker(|\cdot|_G) \le G$. -/
def kernel : Subgroup G := M.modulus.toMonoidHom.ker

@[simp]
theorem mem_kernel_iff (g : G) : g ∈ M.kernel ↔ M.modulus g = 1 := Iff.rfl

/-- The norm-one subgroup $G_1 = \ker(|\cdot|_G)$ is compact. -/
instance compactSpace_kernel : CompactSpace M.kernel := by
  have hset : (M.kernel : Set G) = M.modulus ⁻¹' {1} := by ext g; rfl
  exact isCompact_iff_compactSpace.mp
    (hset ▸ M.isProperMap_modulus.isCompact_preimage isCompact_singleton)

/-- Topological group splitting $G \simeqₜ* G_1 \times \mathbb{R}_{>0}$ induced by the section
$\tau$. -/
def splitEquiv : G ≃ₜ* M.kernel × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.modulus M.sectionHom M.modulus_sectionHom
    M.mem_kernel_iff

@[simp]
theorem splitEquiv_apply_snd (g : G) : (M.splitEquiv g).2 = M.modulus g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd M.modulus M.sectionHom M.modulus_sectionHom
    M.mem_kernel_iff g

@[simp]
theorem coe_splitEquiv_apply_fst (g : G) :
    ((M.splitEquiv g).1 : G) = g * (M.sectionHom (M.modulus g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst M.modulus M.sectionHom
    M.modulus_sectionHom M.mem_kernel_iff g

@[simp]
theorem splitEquiv_symm_apply (p : M.kernel × ℝ≥0ˣ) :
    M.splitEquiv.symm p = (p.1 : G) * M.sectionHom p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply M.modulus M.sectionHom M.modulus_sectionHom
    M.mem_kernel_iff p

/-- Construct a `ModulatedLCAGroup` from a continuous modulus homomorphism with compact kernel and
a continuous homomorphic section (properness follows automatically from the splitting
$G \simeqₜ* G_1 \times \mathbb{R}_{>0}$ with $G_1$ compact). -/
def ofCompactKernel [SecondCountableTopology G] (modulus : G →ₜ* ℝ≥0ˣ)
    (sectionHom : ℝ≥0ˣ →ₜ* G) (hsec : ∀ t : ℝ≥0ˣ, modulus (sectionHom t) = t)
    (hcomp : CompactSpace modulus.toMonoidHom.ker) : ModulatedLCAGroup G where
  modulus := modulus
  isProperMap_modulus := by
    let e : G ≃ₜ* modulus.toMonoidHom.ker × ℝ≥0ˣ :=
      ContinuousMulEquiv.kerProdOfRightInverse modulus sectionHom hsec (fun _ ↦ Iff.rfl)
    have hcomp_snd : IsProperMap (Prod.snd : modulus.toMonoidHom.ker × ℝ≥0ˣ → ℝ≥0ˣ) :=
      isProperMap_snd_of_compactSpace
    have hfactor : (modulus : G → ℝ≥0ˣ) = Prod.snd ∘ e := funext fun g ↦
      (ContinuousMulEquiv.kerProdOfRightInverse_apply_snd modulus sectionHom hsec
        (fun _ ↦ Iff.rfl) g).symm
    rw [hfactor]
    exact hcomp_snd.comp e.toHomeomorph.isProperMap
  sectionHom := sectionHom
  modulus_sectionHom := hsec

end ModulatedLCAGroup

/-! ### Concrete intended-domain instances of modulated LCA groups -/

/-- $\mathbb{R}_{>0} = \mathbb{R}_{\ge 0}^\times$ is an $\mathbb{R}_{>0}$-modulated LCA group with
identity modulus and identity section. -/
def modulatedLCAGroupPosReal : ModulatedLCAGroup ℝ≥0ˣ where
  modulus := ContinuousMonoidHom.id ℝ≥0ˣ
  isProperMap_modulus := isProperMap_id
  sectionHom := ContinuousMonoidHom.id ℝ≥0ˣ
  modulus_sectionHom := fun _ ↦ rfl
  secondCountableTopology := secondCountableTopology_nnrealUnits

/-- For any second-countable compact Hausdorff abelian group $K$, the product
$K \times \mathbb{R}_{>0}$ is an $\mathbb{R}_{>0}$-modulated LCA group via the second projection.
-/
def modulatedLCAGroupCompactProd (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K] :
    ModulatedLCAGroup (K × ℝ≥0ˣ) where
  modulus := ContinuousMonoidHom.snd K ℝ≥0ˣ
  isProperMap_modulus := isProperMap_snd_of_compactSpace
  sectionHom := ContinuousMonoidHom.inr K ℝ≥0ˣ
  modulus_sectionHom := fun _ ↦ rfl
  secondCountableTopology := inferInstance

/-- The idele class group $C_K = \mathbb{I}_K / K^\times$ of a number field $K$, whenever
equipped with a second-countable topology, is an $\mathbb{R}_{>0}$-modulated LCA group via the
idele class norm `TauCeti.GlobalNumberFields.ideleClassNorm` and the infinite-place section
`TauCeti.GlobalNumberFields.ideleClassNormSection K w`. -/
def modulatedIdeleClassGroup (K : Type*) [Field K] [NumberField K]
    [SecondCountableTopology (NumberField.IdeleClassGroup (𝓞 K) K)]
    (w : NumberField.InfinitePlace K) :
    ModulatedLCAGroup (NumberField.IdeleClassGroup (𝓞 K) K) :=
  let modHom : NumberField.IdeleClassGroup (𝓞 K) K →ₜ* ℝ≥0ˣ :=
    ⟨TauCeti.GlobalNumberFields.ideleClassNorm,
      TauCeti.GlobalNumberFields.continuous_ideleClassNorm⟩
  have hcomp : CompactSpace modHom.toMonoidHom.ker := by
    have hker : (modHom.toMonoidHom.ker : Set (NumberField.IdeleClassGroup (𝓞 K) K)) =
        (TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K :
          Set (NumberField.IdeleClassGroup (𝓞 K) K)) :=
      Set.ext fun c ↦ (TauCeti.GlobalNumberFields.IdeleClassGroup.mem_normOne_iff).symm
    exact isCompact_iff_compactSpace.mp
      (hker ▸ TauCeti.GlobalNumberFields.IdeleClassGroup.isCompact_normOne K)
  ModulatedLCAGroup.ofCompactKernel modHom
    (TauCeti.GlobalNumberFields.ideleClassNormSection K w)
    (TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection w)
    hcomp

end SchwartzBruhat
