module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.BirationalRoof
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic

import PaperLib.AlgebraicGeometry.CartierDivisor.LinearSystem
import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck

/-!
# Modification Pullback Injectivity, Rational Discretization, and Generic Birationality

Under standard Lean axioms, this module develops the birational and linear-system prerequisites used
to construct semiample-and-big contractions onto normal projective models:

1. **Injectivity of Cartier and Picard pullbacks along modifications
   (`cartierDivisor_pullback_injective_of_isModification`,
   `lineBundleClass_pullback_injective_of_isModification`)**: for any proper birational
   modification $f \colon Y \to Z$ between normal Noetherian integral schemes with $Y$ separated,
   both $f^* \colon \mathrm{CaDiv}(Z) \to \mathrm{CaDiv}(Y)$ and
   $f^* \colon \mathrm{Pic}(Z) \to \mathrm{Pic}(Y)$ are injective.
2. **Rational discretization of $\mathbb{R}$-linear relations
   (`exists_principalSpan_fin_sum`,
   `exists_nat_mul_add_principal_ge_of_isRLinearEquiv`)**: any $\mathbb{R}$-linear equivalence
   $c_B \mathrm{div}_{\mathbb{R}}(B) \sim_{\mathbb{R}} \alpha \mathrm{div}_{\mathbb{R}}(H) + E$
   with $c_B \ge 0$, $\alpha > 0$, and $E \ge 0$ discretizes over $\mathbb{Q}$ to positive integer
   multiples and a rational unit $u \in K(Y)^\times$ satisfying
   $m_H \mathrm{div}(H) \le m_B \mathrm{div}(B) + \mathrm{div}(u)$.
3. **Zero-divisor bigness collapse (`exists_ample_effective_at_point`,
   `isEmpty_codimensionOnePoint_of_isBigWeilDivisor_zero`)**: on a normal projective variety $Y$
   over a field $k$, if $0 \in \mathrm{Div}_{\mathbb{R}}(Y)$ is a big $\mathbb{R}$-Weil divisor,
   then $Y^{(1)}$ is empty.
4. **Generic birationality of twisted projective morphisms and function-field birationality
   (`exists_twisted_toProjectiveSpace_generic_birational`,
   `isBirational_of_isIso_functionFieldMap`)**: twisting a very ample invertible sheaf
   $\mathcal{L}_H$ by an effective invertible sheaf $\mathcal{L}_E$ whose global section is
   nonvanishing at $\eta_Y$ and completing to a generating section tuple yields a $k$-morphism
   $\psi_0 \colon Y \to \mathbb{P}^N_k$ through which any dominant integral factorization induces an
   isomorphism on function fields and hence (under finite type and separatedness) a birational
   morphism.

## Main declarations

- `AlgebraicGeometry.cartierDivisor_pullback_injective_of_isModification`,
  `AlgebraicGeometry.lineBundleClass_pullback_injective_of_isModification`.
- `AlgebraicGeometry.exists_principalSpan_fin_sum`,
  `AlgebraicGeometry.exists_nat_mul_add_principal_ge_of_isRLinearEquiv`.
- `AlgebraicGeometry.exists_ample_effective_at_point`,
  `AlgebraicGeometry.isEmpty_codimensionOnePoint_of_isBigWeilDivisor_zero`.
- `AlgebraicGeometry.exists_twisted_toProjectiveSpace_generic_birational`,
  `AlgebraicGeometry.isBirational_of_isIso_functionFieldMap`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

noncomputable section

/-! ### Part 1: Injectivity of Cartier and Picard Pullbacks Along Modifications -/

section PullbackInjective

private lemma pullbackRCartier_toRealWeilDivisor_toWeilDivisor {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsNoetherian Y] [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    (f : Y ⟶ Z) [IsDominant f] (E : Scheme.CartierDivisor Z) :
    SchemeRealWeilDivisor.pullbackRCartier f (WeilDivisor.toRealWeilDivisor E.toWeilDivisor)
      (SchemeRealWeilDivisor.isRCartier_toRealWeilDivisor_toWeilDivisor E) =
      WeilDivisor.toRealWeilDivisor (Scheme.CartierDivisor.pullback f E).toWeilDivisor := by
  have hrep : Scheme.RealCartierDivisor.toSchemeRealWeilDivisor ((1 : ℝ) ⊗ₜ[ℤ] E) =
      WeilDivisor.toRealWeilDivisor E.toWeilDivisor := by
    simp [Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul]
  rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f _ hrep,
    Scheme.RealCartierDivisor.pullback_tmul,
    Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul]

/-- Dominant Cartier divisor pullback $f^* \colon \mathrm{CaDiv}(Z) \to \mathrm{CaDiv}(Y)$ is
injective along any modification $f \colon Y \to Z$ between normal Noetherian integral schemes with
$Y$ separated. -/
theorem cartierDivisor_pullback_injective_of_isModification {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [Y.IsSeparated]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    (f : Y ⟶ Z) [IsModification f] :
    Function.Injective (Scheme.CartierDivisor.pullback f) := by
  rw [injective_iff_map_eq_zero]
  intro E hE
  refine Scheme.CartierDivisor.toWeilDivisorHom_injective ?_
  rw [map_zero]
  ext z
  rw [Scheme.CartierDivisor.toWeilDivisorHom_apply, WeilDivisor.coeff_zero]
  obtain ⟨hy_notExc, hfy⟩ := codimOneMap_toRationalMap_of_isModification f z
  let y := (isBirationalContraction_toRationalMap_of_isModification f).codimOneMap z
  have hpb := pullbackRCartier_apply_of_notMem_exceptionalLocus f
    (SchemeRealWeilDivisor.isRCartier_toRealWeilDivisor_toWeilDivisor E)
    (y := y) hy_notExc (z := z) hfy
  rw [pullbackRCartier_toRealWeilDivisor_toWeilDivisor f E, hE,
    ← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_zero, map_zero] at hpb
  have hz0 : (E.toWeilDivisor z : ℝ) = 0 := by
    simpa [WeilDivisor.toRealWeilDivisor_apply] using hpb.symm
  exact Int.cast_eq_zero.mp hz0

/-- Contravariant Picard pullback $f^* \colon \mathrm{Pic}(Z) \to \mathrm{Pic}(Y)$ is injective
along any modification $f \colon Y \to Z$ between normal Noetherian integral schemes with $Y$
separated. -/
theorem lineBundleClass_pullback_injective_of_isModification {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [Y.IsSeparated]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    (f : Y ⟶ Z) [IsModification f] :
    Function.Injective (LineBundleClass.pullback f) := by
  intro a₁ a₂ h
  obtain ⟨D₁, rfl⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective a₁
  obtain ⟨D₂, rfl⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective a₂
  let D : Scheme.CartierDivisor Z := D₁ - D₂
  have hD_pb : (Scheme.CartierDivisor.pullback f D).toLineBundleClass = 1 := by
    rw [← Scheme.CartierDivisor.toLineBundleClass_pullback,
      show D.toLineBundleClass = D₁.toLineBundleClass * D₂.toLineBundleClass⁻¹ by
        simp [D, sub_eq_add_neg, Scheme.CartierDivisor.toLineBundleClass_add,
          Scheme.CartierDivisor.toLineBundleClass_neg],
      LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, h, mul_inv_cancel]
  have hdiv0 : Scheme.CartierDivisor.divisorClass (Scheme.CartierDivisor.pullback f D) = 0 := by
    apply (Scheme.CartierDivisor.classGroupAddEquivLineBundleClass Y).injective
    rw [map_zero, Scheme.CartierDivisor.classGroupAddEquivLineBundleClass_divisorClass, hD_pb,
      ofMul_one]
  obtain ⟨g_Y, hg_Y⟩ := Scheme.CartierDivisor.divisorClass_eq_zero_iff.mp hdiv0
  let g_Z : Z.functionFieldˣ :=
    Units.map (IsBirational.functionFieldRingEquiv f).symm.toRingHom.toMonoidHom g_Y
  have hg_map : Units.map f.functionFieldMap.hom.toMonoidHom g_Z = g_Y := by
    ext
    exact IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply f _
  have hpb_eq : Scheme.CartierDivisor.pullback f D =
      Scheme.CartierDivisor.pullback f (Scheme.principalCartierDivisor Z g_Z) := by
    rw [Scheme.CartierDivisor.pullback_principalCartierDivisor, hg_map, hg_Y]
  have hD_eq : D = Scheme.principalCartierDivisor Z g_Z :=
    cartierDivisor_pullback_injective_of_isModification f hpb_eq
  have hD_cls : D.toLineBundleClass = 1 := by
    rw [hD_eq, Scheme.CartierDivisor.toLineBundleClass_principalCartierDivisor]
  have hmul : D₁.toLineBundleClass * D₂.toLineBundleClass⁻¹ = 1 := by
    simpa [D, sub_eq_add_neg, Scheme.CartierDivisor.toLineBundleClass_add,
      Scheme.CartierDivisor.toLineBundleClass_neg] using hD_cls
  exact mul_inv_eq_one.mp hmul

end PullbackInjective

/-! ### Part 2: Rational Discretization of Real Linear Relations -/

section RationalDiscretization

private lemma exists_ratLinearMap_one_and_pos (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x) :
    ∃ π : ℝ →ₗ[ℚ] ℚ, π 1 = 1 ∧ ∀ x ∈ s, 0 < π x := by
  classical
  let U : Submodule ℚ ℝ := Submodule.span ℚ (insert (1 : ℝ) (s : Set ℝ))
  have h1U : (1 : ℝ) ∈ U := Submodule.subset_span (Set.mem_insert 1 _)
  let v₀ : U := ⟨1, h1U⟩
  let t : ℚ →ₗ[ℚ] U := LinearMap.toSpanSingleton ℚ U v₀
  have ht_inj : Function.Injective t := fun q₁ q₂ hq ↦ by
    simpa only [t, LinearMap.toSpanSingleton_apply, SetLike.val_smul, v₀, Rat.smul_def,
      smul_eq_mul, mul_one, Rat.cast_inj] using congrArg (fun u : U ↦ (u : ℝ)) hq
  let L₀ : Submodule ℚ U := LinearMap.range t
  obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L₀
  let coord₀ : U →ₗ[ℚ] ℚ := LinearMap.linearProjOfIsCompl W t ht_inj hLW
  let projW : U →ₗ[ℚ] W := W.projectionOnto L₀ hLW.symm
  have _ : FiniteDimensional ℚ U := FiniteDimensional.span_of_finite ℚ (s.finite_toSet.insert 1)
  let b := Module.finBasis ℚ W
  let m : ℕ := Module.finrank ℚ W
  have hu_decomp (u : U) : u = coord₀ u • v₀ + (projW u : U) := by
    have hsum := Submodule.projection_add_projection_eq_self hLW u
    obtain ⟨q, hq⟩ := LinearMap.mem_range.mp (Submodule.projection_apply_mem hLW u)
    have hcq : coord₀ u = q := by
      change (LinearEquiv.ofInjective t ht_inj).symm (L₀.projectionOnto W hLW u) = q
      rw [show L₀.projectionOnto W hLW u = ⟨t q, by simp [L₀]⟩ from Subtype.ext hq.symm]
      exact (LinearEquiv.ofInjective t ht_inj).symm_apply_apply q
    rw [← hcq] at hq
    exact (show L₀.projection W hLW u = coord₀ u • v₀ by simpa [t] using hq.symm) ▸ hsum.symm
  let uOf (x : {x // x ∈ s}) : U := ⟨x.1, Submodule.subset_span (Set.mem_insert_of_mem _ x.2)⟩
  let denom (x : {x // x ∈ s}) : ℝ := ∑ j : Fin m, |(b.repr (projW (uOf x)) j : ℝ)| + 1
  have hdenom_pos (x : {x // x ∈ s}) : 0 < denom x :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
  let δ : ℝ := if h : s.Nonempty then s.attach.inf' h.attach (fun x ↦ x.1 / denom x) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with h
    · rw [Finset.lt_inf'_iff]; exact fun x _ ↦ div_pos (hs x.1 x.2) (hdenom_pos x)
    · exact zero_lt_one
  choose y hy using fun j : Fin m ↦ (by
    obtain ⟨y, hy₁, hy₂⟩ := exists_rat_btwn
      (show (((b j : W) : U).1 - δ) < ((b j : W) : U).1 + δ by linarith)
    exact ⟨y, abs_lt.mpr ⟨by linarith, by linarith⟩⟩ :
      ∃ y : ℚ, |((b j : W) : U).1 - (y : ℝ)| < δ)
  let f : U →ₗ[ℚ] ℚ := coord₀ + (b.constr ℚ y) ∘ₗ projW
  obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
  let π : ℝ →ₗ[ℚ] ℚ := f ∘ₗ U.projectionOnto V hUV
  have hf_val (u : U) : (u : ℝ) - (f u : ℝ) =
      ∑ j : Fin m, (b.repr (projW u) j : ℝ) * (((b j : W) : U).1 - (y j : ℝ)) := by
    have h1 := congrArg (fun z : U ↦ (z : ℝ)) (hu_decomp u)
    rw [show (projW u : U) = ∑ j : Fin m, b.repr (projW u) j • (b j : U) by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        (congrArg (fun w : W ↦ (w : U)) (b.sum_repr (projW u))).symm] at h1
    have hb : (b.constr ℚ y) (projW u) = ∑ j : Fin m, b.repr (projW u) j * y j := by
      conv_lhs => rw [← b.sum_repr (projW u)]
      simp only [map_sum, map_smul, Module.Basis.constr_basis, smul_eq_mul]; rfl
    rw [show (u : ℝ) = (coord₀ u : ℝ) +
        ∑ j : Fin m, (b.repr (projW u) j : ℝ) * ((b j : W) : U).1 by
      simpa only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, v₀,
        Rat.smul_def, smul_eq_mul, mul_one] using h1,
      show (f u : ℝ) = (coord₀ u : ℝ) + ∑ j : Fin m, (b.repr (projW u) j : ℝ) * (y j : ℝ) by
      simp only [f, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, hb,
        Rat.cast_add, Rat.cast_sum, Rat.cast_mul],
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨π, ?_, fun x hx ↦ ?_⟩
  · have hproj1 : U.projectionOnto V hUV 1 = v₀ := U.projectionOnto_apply_of_mem_left hUV h1U
    have hW1 : projW v₀ = 0 := Submodule.projectionOnto_apply_of_mem_right hLW.symm
      (LinearMap.mem_range.mpr ⟨1, by simp [t]⟩)
    have hc1 : coord₀ v₀ = 1 := by
      simpa [t] using LinearMap.linearProjOfIsCompl_apply_left (q := W) t ht_inj hLW 1
    simp only [π, LinearMap.coe_comp, Function.comp_apply, hproj1, f, LinearMap.add_apply,
      hc1, hW1, map_zero, add_zero]
  · let xs : {z // z ∈ s} := ⟨x, hx⟩
    have hprojx : U.projectionOnto V hUV x = uOf xs :=
      U.projectionOnto_apply_of_mem_left hUV (uOf xs).2
    have hle_δ : δ ≤ x / denom xs := by
      have hne : s.Nonempty := ⟨x, hx⟩
      calc δ = s.attach.inf' hne.attach (fun z ↦ z.1 / denom z) := by
            dsimp only [δ]; split_ifs; rfl
        _ ≤ xs.1 / denom xs := Finset.inf'_le _ (Finset.mem_attach s xs)
    have hdiff : |x - (f (uOf xs) : ℝ)| < x :=
      calc |x - (f (uOf xs) : ℝ)|
          = |∑ j : Fin m, (b.repr (projW (uOf xs)) j : ℝ) *
              (((b j : W) : U).1 - (y j : ℝ))| := congrArg abs (hf_val (uOf xs))
        _ ≤ ∑ j : Fin m, |(b.repr (projW (uOf xs)) j : ℝ)| *
              |((b j : W) : U).1 - (y j : ℝ)| := (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
        _ ≤ (∑ j : Fin m, |(b.repr (projW (uOf xs)) j : ℝ)|) * δ := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy j).le (abs_nonneg _)
        _ < denom xs * δ := mul_lt_mul_of_pos_right (by dsimp only [denom]; linarith) hδ_pos
        _ ≤ denom xs * (x / denom xs) := mul_le_mul_of_nonneg_left hle_δ (hdenom_pos xs).le
        _ = x := mul_div_cancel₀ _ (hdenom_pos xs).ne'
    have hpos_real : (0 : ℝ) < (f (uOf xs) : ℝ) := by linarith [(abs_sub_lt_iff.mp hdiff).1]
    simpa only [π, LinearMap.coe_comp, Function.comp_apply, hprojx] using Rat.cast_pos.mp hpos_real

private lemma principalDivisor_zsmul {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (n : ℤ) (g : Additive X.functionFieldˣ) :
    (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (n • g) =
      n • (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g := by
  induction n using Int.induction_on with
  | zero => simp [WeilDivisor.OrderSystem.principalDivisor_zero]
  | succ k ih =>
    rw [add_smul, one_smul, WeilDivisor.OrderSystem.principalDivisor_add, ih, add_smul, one_smul]
  | pred k ih =>
    rw [sub_smul, one_smul, WeilDivisor.OrderSystem.principalDivisor_sub, ih, sub_smul, one_smul]

private lemma principalDivisor_sum {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    {ι : Type*} (s : Finset ι) (g : ι → Additive X.functionFieldˣ) :
    (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (∑ i ∈ s, g i) =
      ∑ i ∈ s, (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [WeilDivisor.OrderSystem.principalDivisor_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      WeilDivisor.OrderSystem.principalDivisor_add, ih]

/-- Every element of `SchemeRealWeilDivisor.principalSpan` on a Noetherian integral scheme is a
finite $\mathbb{R}$-linear combination of principal Weil divisors of rational units. -/
theorem exists_principalSpan_fin_sum {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    {D : SchemeRealWeilDivisor X} (hD : D ∈ SchemeRealWeilDivisor.principalSpan (X := X)) :
    ∃ (t : ℕ) (r : Fin t → ℝ) (u : Fin t → X.functionFieldˣ),
      D = ∑ l : Fin t, r l • WeilDivisor.toRealWeilDivisor
        ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul (u l))) := by
  refine Submodule.span_induction
    (p := fun z _ ↦ ∃ (t : ℕ) (r : Fin t → ℝ) (u : Fin t → X.functionFieldˣ),
      z = ∑ l : Fin t, r l • WeilDivisor.toRealWeilDivisor
        ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul (u l))))
    ?_ ⟨0, Fin.elim0, Fin.elim0, by simp⟩ ?_ ?_ hD
  · rintro _ ⟨g, rfl⟩
    exact ⟨1, fun _ ↦ 1, fun _ ↦ Additive.toMul g, by simp⟩
  · rintro _ _ _ _ ⟨t₁, r₁, u₁, rfl⟩ ⟨t₂, r₂, u₂, rfl⟩
    refine ⟨t₁ + t₂, Fin.addCases r₁ r₂, Fin.addCases u₁ u₂, ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
  · rintro c _ _ ⟨t, r, u, rfl⟩
    refine ⟨t, fun l ↦ c * r l, u, ?_⟩
    simp [Finset.smul_sum, mul_smul]

private lemma rat_clear_denom (q : ℚ) (N : ℕ) (hN : q.den ∣ N) :
    (((q * (N : ℚ)).num : ℤ) : ℚ) = q * (N : ℚ) := by
  obtain ⟨k, hk⟩ := hN
  have hq : q * (N : ℚ) = ((q.num * (k : ℤ) : ℤ) : ℚ) := by
    rw [hk, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]
  rw [hq, Rat.num_intCast]

/-- **Rational Discretization of $\mathbb{R}$-Linear Relations**: given Cartier divisors $B, H$ on a
Noetherian integral scheme $Y$, real scalars $c_B \ge 0$ and $\alpha > 0$, and an effective
$\mathbb{R}$-Weil divisor $E \ge 0$ such that
$c_B \mathrm{div}_{\mathbb{R}}(B) \sim_{\mathbb{R}} \alpha \mathrm{div}_{\mathbb{R}}(H) + E$,
there exist integers $m_B \ge 0$, $m_H \ge 1$ (with $m_B \ge 1$ when $c_B > 0$ and $m_B = 0$ when
$c_B = 0$) and a rational unit $u \in K(Y)^\times$ satisfying
$m_H \mathrm{div}(H) \le m_B \mathrm{div}(B) + \mathrm{div}(u)$. -/
theorem exists_nat_mul_add_principal_ge_of_isRLinearEquiv {Y : Scheme.{u}}
    [IsIntegral Y] [IsNoetherian Y] (B H : Scheme.CartierDivisor Y) {c_B α : ℝ}
    (hc_B : 0 ≤ c_B) (hα : 0 < α) {E : SchemeRealWeilDivisor Y} (hE : 0 ≤ E)
    (hlin : SchemeRealWeilDivisor.IsRLinearEquiv
      (c_B • WeilDivisor.toRealWeilDivisor B.toWeilDivisor)
      (α • WeilDivisor.toRealWeilDivisor H.toWeilDivisor + E)) :
    ∃ (m_B m_H : ℕ) (u : Y.functionFieldˣ),
      (0 < c_B → 0 < m_B) ∧ (c_B = 0 → m_B = 0) ∧ 0 < m_H ∧
        (m_H : ℤ) • H.toWeilDivisor ≤ (m_B : ℤ) • B.toWeilDivisor +
          (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul u) := by
  classical
  obtain ⟨t, r, u_fn, hspan⟩ := exists_principalSpan_fin_sum hlin.symm
  let P (l : Fin t) : SchemeWeilDivisor Y :=
    (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul (u_fn l))
  have hrel (y : CodimensionOnePoint Y) :
      c_B * (B.toWeilDivisor y : ℝ) + ∑ l : Fin t, r l * (P l y : ℝ) =
        α * (H.toWeilDivisor y : ℝ) + E y := by
    have hy := congrArg (fun D : SchemeRealWeilDivisor Y ↦ D y) hspan
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Finset.sum_apply',
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      WeilDivisor.toRealWeilDivisor_apply] at hy
    change α * (H.toWeilDivisor y : ℝ) + E y - c_B * (B.toWeilDivisor y : ℝ) =
      ∑ l : Fin t, r l * (P l y : ℝ) at hy
    linarith
  let S_pos : Finset ℝ :=
    insert α ((if 0 < c_B then {c_B} else ∅) ∪ (E.support.image (fun y ↦ E y)))
  have hS_pos : ∀ x ∈ S_pos, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hα
    · rcases Finset.mem_union.mp hx' with hc | hEy
      · split_ifs at hc with hc_pos
        · exact Finset.mem_singleton.mp hc ▸ hc_pos
        · exact (Finset.notMem_empty x hc).elim
      · obtain ⟨y, hy_supp, rfl⟩ := Finset.mem_image.mp hEy
        exact lt_of_le_of_ne (hE y) (Finsupp.mem_support_iff.mp hy_supp).symm
  obtain ⟨π, _, hπ_pos⟩ := exists_ratLinearMap_one_and_pos S_pos hS_pos
  have hπ_int (z : ℤ) (x : ℝ) : π (x * (z : ℝ)) = z • π x := by
    have hq : x * (z : ℝ) = (z : ℚ) • x := by rw [Rat.smul_def, Rat.cast_intCast, mul_comm]
    rw [hq, π.map_smul, zsmul_eq_mul, Rat.smul_def, Rat.cast_intCast]
  have hπ_α : 0 < π α := hπ_pos α (Finset.mem_insert_self _ _)
  have hπ_cB_nonneg : 0 ≤ π c_B := by
    rcases eq_or_lt_of_le hc_B with rfl | hc_pos
    · simp
    · exact (hπ_pos c_B (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (by simp [hc_pos])))).le
  have hπ_Ey (y : CodimensionOnePoint Y) : 0 ≤ π (E y) := by
    by_cases hy : y ∈ E.support
    · exact (hπ_pos (E y) (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)))).le
    · rw [Finsupp.notMem_support_iff.mp hy, map_zero]
  let N : ℕ := (π c_B).den * (π α).den * ∏ l : Fin t, (π (r l)).den
  have hN_pos : 0 < N :=
    mul_pos (mul_pos (Rat.den_pos _) (Rat.den_pos _))
      (Finset.prod_pos fun l _ ↦ Rat.den_pos _)
  have hdvd_cB : (π c_B).den ∣ N := ⟨(π α).den * ∏ l, (π (r l)).den, by ring⟩
  have hdvd_α : (π α).den ∣ N := ⟨(π c_B).den * ∏ l, (π (r l)).den, by ring⟩
  have hdvd_r (l : Fin t) : (π (r l)).den ∣ N :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i ↦ (π (r i)).den) (Finset.mem_univ l)) _
  let zB : ℤ := (π c_B * (N : ℚ)).num
  let zH : ℤ := (π α * (N : ℚ)).num
  let zr (l : Fin t) : ℤ := (π (r l) * (N : ℚ)).num
  have hzB_nonneg : 0 ≤ zB :=
    Rat.num_nonneg.mpr (mul_nonneg hπ_cB_nonneg (Nat.cast_nonneg N))
  have hzH_pos : 0 < zH :=
    Rat.num_pos.mpr (mul_pos hπ_α (Nat.cast_pos.mpr hN_pos))
  let m_B : ℕ := zB.toNat
  let m_H : ℕ := zH.toNat
  have hmB_coe : (m_B : ℤ) = zB := Int.toNat_of_nonneg hzB_nonneg
  have hmH_coe : (m_H : ℤ) = zH := Int.toNat_of_nonneg hzH_pos.le
  let u_tot : Y.functionFieldˣ := ∏ l : Fin t, u_fn l ^ zr l
  have hP_tot : (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul u_tot) =
      ∑ l : Fin t, zr l • P l := by
    have hadd : Additive.ofMul u_tot = ∑ l : Fin t, zr l • Additive.ofMul (u_fn l) := by
      simp [u_tot, ofMul_prod, ofMul_zpow]
    rw [hadd, principalDivisor_sum]
    exact Finset.sum_congr rfl fun l _ ↦ principalDivisor_zsmul (zr l) _
  refine ⟨m_B, m_H, u_tot, ?_, ?_, Int.lt_toNat.mpr hzH_pos, fun y ↦ ?_⟩
  · intro hc_pos
    have hπ_cB_pos : 0 < π c_B :=
      hπ_pos c_B (Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp [hc_pos])))
    exact Int.lt_toNat.mpr (Rat.num_pos.mpr (mul_pos hπ_cB_pos (Nat.cast_pos.mpr hN_pos)))
  · intro hc0
    subst hc0
    simp [m_B, zB]
  · have hπ_eq := congrArg π (hrel y)
    rw [map_add, map_add, map_sum, hπ_int (B.toWeilDivisor y) c_B,
      hπ_int (H.toWeilDivisor y) α] at hπ_eq
    have hsum_int : ∑ x : Fin t, π (r x * (P x y : ℝ)) = ∑ x : Fin t, P x y • π (r x) :=
      Finset.sum_congr rfl fun l _ ↦ hπ_int (P l y) (r l)
    rw [hsum_int] at hπ_eq
    have hq_le : (H.toWeilDivisor y : ℚ) * (π α * (N : ℚ)) ≤
        (B.toWeilDivisor y : ℚ) * (π c_B * (N : ℚ)) +
          ∑ l : Fin t, (P l y : ℚ) * (π (r l) * (N : ℚ)) := by
      have hmul := congrArg (· * (N : ℚ)) hπ_eq
      simp only [zsmul_eq_mul, add_mul, Finset.sum_mul, mul_assoc] at hmul
      have hEN : 0 ≤ π (E y) * (N : ℚ) := mul_nonneg (hπ_Ey y) (Nat.cast_nonneg N)
      linarith
    rw [← rat_clear_denom (π α) N hdvd_α, ← rat_clear_denom (π c_B) N hdvd_cB] at hq_le
    have hsum_zr : ∑ l : Fin t, (P l y : ℚ) * (π (r l) * (N : ℚ)) =
        ∑ l : Fin t, (P l y : ℚ) * (zr l : ℚ) :=
      Finset.sum_congr rfl fun l _ ↦ by rw [rat_clear_denom (π (r l)) N (hdvd_r l)]
    rw [hsum_zr] at hq_le
    change (H.toWeilDivisor y : ℚ) * (zH : ℚ) ≤
      (B.toWeilDivisor y : ℚ) * (zB : ℚ) + ∑ l : Fin t, (P l y : ℚ) * (zr l : ℚ) at hq_le
    have hint_le : zH * H.toWeilDivisor y ≤
        zB * B.toWeilDivisor y + ∑ l : Fin t, zr l * P l y := by
      have hcast : ((zH * H.toWeilDivisor y : ℤ) : ℚ) ≤
          ((zB * B.toWeilDivisor y + ∑ l : Fin t, zr l * P l y : ℤ) : ℚ) := by
        push_cast
        have hcomm_sum : ∑ l : Fin t, (zr l : ℚ) * (P l y : ℚ) =
            ∑ l : Fin t, (P l y : ℚ) * (zr l : ℚ) :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        linarith
      exact Int.cast_le.mp hcast
    rw [hP_tot]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Finset.sum_apply', Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hmB_coe, hmH_coe]
    exact hint_le

end RationalDiscretization

/-! ### Part 3: The Zero-Divisor Bigness Collapse -/

section ZeroBigCollapse

private lemma isField_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (hA : IsField A)
    (e : A ≃+* B) : IsField B where
  exists_pair_ne := ⟨e 0, e 1, fun h ↦ by
    obtain ⟨x, y, hxy⟩ := hA.exists_pair_ne
    have h01 : (0 : A) ≠ 1 := fun h01 ↦ hxy (by
      have : Subsingleton A := subsingleton_of_zero_eq_one h01
      exact Subsingleton.elim x y)
    exact h01 (e.injective h)⟩
  mul_comm := mul_comm
  mul_inv_cancel {b} hb := by
    have ha : e.symm b ≠ 0 := fun h ↦ hb (by simpa using congrArg e h)
    obtain ⟨c, hc⟩ := hA.mul_inv_cancel ha
    refine ⟨e c, ?_⟩
    rw [← e.apply_symm_apply b, ← map_mul, hc, map_one]

private lemma one_le_coeff_toWeilDivisor_of_notMem_trivialOpen {X : Scheme.{u}}
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] {E : Scheme.CartierDivisor X}
    (hE : E.IsEffective) {x : CodimensionOnePoint X} (hx : (x : X) ∉ E.trivialOpen) :
    1 ≤ E.toWeilDivisor x := by
  have hnonneg : 0 ≤ E.toWeilDivisor x :=
    (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme E).mp hE x
  suffices E.toWeilDivisor x ≠ 0 by omega
  intro h0
  apply hx
  obtain ⟨f, hf⟩ := E.exists_isLocalEquationAt x.1
  obtain ⟨V, hxV, hV⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hf
  have : Nonempty V := ⟨⟨x.1, hxV⟩⟩
  have hord : X.ord (f : X.functionField) x.1 = 0 := by
    rw [← Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord E x hxV f hV]; exact h0
  have : IsDiscreteValuationRing (X.presheaf.stalk x.1) :=
    CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme x
  obtain ⟨a, ha⟩ := Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg (x := x.1) hord.ge
  obtain ⟨b, hb⟩ := Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg (x := x.1)
    (f := ((f⁻¹ : X.functionFieldˣ) : X.functionField)) (by
      rw [Units.val_inv_eq_inv_val, Scheme.ord_inv, hord, neg_zero])
  have hab : a * b = 1 := IsFractionRing.injective (X.presheaf.stalk x.1) X.functionField
    (by rw [map_mul, ha, hb, map_one, Units.mul_inv])
  obtain ⟨W₁, hxW₁, s₁, hs₁⟩ := X.presheaf.exists_germ_eq (x := x.1) a
  obtain ⟨W₂, hxW₂, s₂, hs₂⟩ := X.presheaf.exists_germ_eq (x := x.1) b
  let W : X.Opens := V ⊓ (W₁ ⊓ W₂)
  have hxW : x.1 ∈ W := ⟨hxV, hxW₁, hxW₂⟩
  have : Nonempty W := ⟨⟨x.1, hxW⟩⟩
  let r₁ : Γ(X, W) := X.presheaf.map (homOfLE (inf_le_right.trans inf_le_left)).op s₁
  let r₂ : Γ(X, W) := X.presheaf.map (homOfLE (inf_le_right.trans inf_le_right)).op s₂
  have hr₁ : X.germToFunctionField W r₁ = (f : X.functionField) := by
    rw [← X.algebraMap_germ_eq_germToFunctionField hxW r₁, TopCat.Presheaf.germ_res_apply, hs₁, ha]
  have hr₂ : X.germToFunctionField W r₂ = ((f⁻¹ : X.functionFieldˣ) : X.functionField) := by
    rw [← X.algebraMap_germ_eq_germToFunctionField hxW r₂, TopCat.Presheaf.germ_res_apply, hs₂, hb]
  have hr12 : r₁ * r₂ = 1 := X.germToFunctionField_injective W
    (by rw [map_mul, hr₁, hr₂, map_one, Units.mul_inv])
  let u : Γ(X, W)ˣ := Units.mkOfMulEqOne r₁ r₂ hr12
  have huf : Units.map (X.germToFunctionField W).hom u = f := Units.ext hr₁
  have hEW : E |_ W = 0 := by
    rw [← Scheme.CartierDivisor.rationalUnitClass_eq_of_le (W := W) inf_le_left hV, ← huf,
      Scheme.rationalUnitClass_germToFunctionField_eq_zero]
  exact Scheme.CartierDivisor.le_trivialOpen_iff.mpr hEW hxW

private lemma toLineBundleClass_nsmul {X : Scheme.{u}} [IsIntegral X]
    (m : ℕ) (C : Scheme.CartierDivisor X) :
    (m • C).toLineBundleClass = C.toLineBundleClass ^ m := by
  induction m with
  | zero => rw [zero_smul, pow_zero, Scheme.CartierDivisor.toLineBundleClass_zero]
  | succ k ih => rw [succ_nsmul, pow_succ, Scheme.CartierDivisor.toLineBundleClass_add, ih]

private lemma exists_divOfSection_pow_mem {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    {C : Scheme.CartierDivisor Y} (hC : C.toLineBundleClass.IsAmple) (x₀ : Y) :
    ∃ (m : ℕ) (_ : 0 < m) (C' : Scheme.CartierDivisor Y),
      C'.IsEffective ∧ C'.toLineBundleClass.IsAmple ∧ x₀ ∈ C'.trivialOpen ∧
        IsAffineOpen C'.trivialOpen ∧
        SchemeRealWeilDivisor.IsRLinearEquiv
          (WeilDivisor.toRealWeilDivisor C'.toWeilDivisor)
          ((m : ℝ) • WeilDivisor.toRealWeilDivisor C.toWeilDivisor) := by
  obtain ⟨m, hm, L, hL, s, hxs, _, haff⟩ :=
    hC.exists_mem_nonvanishingLocus_le (U := ⊤) (Opens.mem_top x₀)
  have hmC : (m • C).toLineBundleClass = LineBundleClass.mk L :=
    (toLineBundleClass_nsmul m C).trans hL.symm
  obtain ⟨e⟩ := Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mp hmC
  let t : Γ((m • C).sheaf, ⊤) := e.inv.app ⊤ s
  have hnv : (m • C).sheaf.nonvanishingLocus t = L.obj.nonvanishingLocus s :=
    Scheme.Modules.nonvanishingLocus_hom_app e.symm s
  have ht : t ≠ 0 := fun h0 ↦ by
    have : x₀ ∈ (⊥ : Y.Opens) := by
      rwa [← Scheme.Modules.nonvanishingLocus_zero (M := (m • C).sheaf) ⊤, ← h0, hnv]
    exact this
  let C' := (m • C).divOfSection ht
  refine ⟨m, hm, C', (m • C).isEffective_divOfSection ht, ?_, ?_, ?_, ?_⟩
  · rw [(m • C).toLineBundleClass_divOfSection ht, toLineBundleClass_nsmul]
    exact hC.pow hm
  · rwa [(m • C).trivialOpen_divOfSection ht, hnv]
  · rwa [(m • C).trivialOpen_divOfSection ht, hnv]
  · rw [SchemeRealWeilDivisor.isRLinearEquiv_iff]
    have hpc : (Scheme.principalCartierDivisor Y ((m • C).sectionRationalUnit ht)).toWeilDivisor =
        (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor
          (Additive.ofMul ((m • C).sectionRationalUnit ht)) := by
      simpa using Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor (X := Y)
        (Additive.ofMul ((m • C).sectionRationalUnit ht))
    have hdiv : C'.toWeilDivisor = m • C.toWeilDivisor +
        (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor
          (Additive.ofMul ((m • C).sectionRationalUnit ht)) := by
      dsimp only [C']
      rw [Scheme.CartierDivisor.divOfSection_def, ← Scheme.CartierDivisor.toWeilDivisorHom_apply,
        map_add, map_nsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply,
        Scheme.CartierDivisor.toWeilDivisorHom_apply, hpc]
    rw [hdiv, map_add, map_nsmul, Nat.cast_smul_eq_nsmul, add_sub_cancel_left]
    exact Submodule.subset_span ⟨_, rfl⟩

/-- Any big $\mathbb{R}$-Weil divisor $D$ on a normal Noetherian integral scheme $Y$ decomposes at
any prescribed point $x_0 \in Y$ as $D \sim_{\mathbb{R}} \alpha \mathrm{div}_{\mathbb{R}}(H) + E$
with $\alpha > 0$, $E \ge 0$, and $H$ an effective ample Cartier divisor whose triviality open is
affine and contains $x_0$. -/
theorem exists_ample_effective_at_point {Y : Scheme.{u}}
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] (x₀ : Y) {D : SchemeRealWeilDivisor Y}
    (hD : SchemeRealWeilDivisor.IsBigWeilDivisor D) :
    ∃ (α : ℝ) (H : Scheme.CartierDivisor Y) (E : SchemeRealWeilDivisor Y),
      0 < α ∧ H.IsEffective ∧ H.toLineBundleClass.IsAmple ∧ x₀ ∈ H.trivialOpen ∧
        IsAffineOpen H.trivialOpen ∧ 0 ≤ E ∧
        SchemeRealWeilDivisor.IsRLinearEquiv D
          (α • WeilDivisor.toRealWeilDivisor H.toWeilDivisor + E) := by
  classical
  obtain ⟨A, E₀, ⟨n, hn, c, C, hc, hC, hlinA⟩, hE₀, hlinD⟩ := hD
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨m₀, hm₀, H, hH_eff, hH_amp, hx₀H, hH_aff, hlinH⟩ :=
    exists_divOfSection_pow_mem (hC i₀) x₀
  choose k_fn hk_fn E_fn hE_eff _ _ _ hE_lin using
    fun i : Fin n ↦ exists_divOfSection_pow_mem (hC i) x₀
  let E_rest : SchemeRealWeilDivisor Y :=
    ∑ i ∈ Finset.univ.erase i₀,
      (c i / (k_fn i : ℝ)) • WeilDivisor.toRealWeilDivisor (E_fn i).toWeilDivisor
  have hE_rest_nonneg : 0 ≤ E_rest := by
    refine Finset.sum_nonneg fun i _ ↦ smul_nonneg
      (div_nonneg (hc i).le (Nat.cast_nonneg _)) fun y ↦ ?_
    simp only [Finsupp.coe_zero, Pi.zero_apply, WeilDivisor.toRealWeilDivisor_apply]
    have hy := (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme
      (E_fn i)).mp (hE_eff i) y
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hy
    exact_mod_cast hy
  let α : ℝ := c i₀ / (m₀ : ℝ)
  have hα : 0 < α := div_pos (hc i₀) (Nat.cast_pos.mpr hm₀)
  have hterm₀ : SchemeRealWeilDivisor.IsRLinearEquiv
      (c i₀ • WeilDivisor.toRealWeilDivisor (C i₀).toWeilDivisor)
      (α • WeilDivisor.toRealWeilDivisor H.toWeilDivisor) := by
    have hm₀_ne : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₀.ne'
    have h1 := hlinH.symm.smul α
    rwa [smul_smul, div_mul_cancel₀ _ hm₀_ne] at h1
  have hterm_rest : ∀ i : Fin n, SchemeRealWeilDivisor.IsRLinearEquiv
      (c i • WeilDivisor.toRealWeilDivisor (C i).toWeilDivisor)
      ((c i / (k_fn i : ℝ)) • WeilDivisor.toRealWeilDivisor (E_fn i).toWeilDivisor) := fun i ↦ by
    have hk_ne : (k_fn i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk_fn i).ne'
    have h1 := (hE_lin i).symm.smul (c i / (k_fn i : ℝ))
    rwa [smul_smul, div_mul_cancel₀ _ hk_ne] at h1
  have hsum_s : ∀ s : Finset (Fin n), SchemeRealWeilDivisor.IsRLinearEquiv
      (∑ i ∈ s, c i • WeilDivisor.toRealWeilDivisor (C i).toWeilDivisor)
      (∑ i ∈ s, (c i / (k_fn i : ℝ)) • WeilDivisor.toRealWeilDivisor (E_fn i).toWeilDivisor) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact SchemeRealWeilDivisor.IsRLinearEquiv.refl 0
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hterm_rest a).add ih
  have hsum_lin : SchemeRealWeilDivisor.IsRLinearEquiv
      (∑ i : Fin n, c i • WeilDivisor.toRealWeilDivisor (C i).toWeilDivisor)
      (α • WeilDivisor.toRealWeilDivisor H.toWeilDivisor + E_rest) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact hterm₀.add (hsum_s (Finset.univ.erase i₀))
  refine ⟨α, H, E_rest + E₀, hα, hH_eff, hH_amp, hx₀H, hH_aff, add_nonneg hE_rest_nonneg hE₀, ?_⟩
  rw [← add_assoc]
  exact hlinD.trans ((hlinA.trans hsum_lin).add (SchemeRealWeilDivisor.IsRLinearEquiv.refl E₀))

/-- On a normal projective variety $Y$ over a field $k$, if $0 \in \mathrm{Div}_{\mathbb{R}}(Y)$ is
a big $\mathbb{R}$-Weil divisor, then $Y$ has no codimension-one points ($Y^{(1)} = \emptyset$). -/
theorem isEmpty_codimensionOnePoint_of_isBigWeilDivisor_zero (k : Type u) [Field k]
    {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
    [IsNoetherian Y] [Y.IsProjectiveOver k]
    (h0big : SchemeRealWeilDivisor.IsBigWeilDivisor (0 : SchemeRealWeilDivisor Y)) :
    IsEmpty (CodimensionOnePoint Y) := ⟨fun y₀ ↦ by
  have : Y.IsProjectiveVarietyOver k :=
    (Scheme.isProjectiveVarietyOver_iff_isIntegral_and_isProjectiveOver k).mpr ⟨‹_›, ‹_›⟩
  obtain ⟨α, C', E, hα, hC'_eff, _, hy₀V, hV_aff, hE, hlin0⟩ :=
    exists_ample_effective_at_point y₀.1 h0big
  let V : Y.Opens := C'.trivialOpen
  have hηV : genericPoint Y ∈ V :=
    (genericPoint_specializes y₀.1).mem_open V.2 hy₀V
  have : Nonempty V := ⟨⟨y₀.1, hy₀V⟩⟩
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, Opens.mem_top _⟩⟩
  have hfield_top : IsField Γ(Y, ⊤) :=
    Scheme.isField_globalSections_of_isReduced_of_connectedSpace (k := k) (X := Y)
  have hex_z₁ : ∃ z₁ : CodimensionOnePoint Y, 1 ≤ C'.toWeilDivisor z₁ := by
    by_contra hno
    push Not at hno
    have hall_mem : ∀ z : CodimensionOnePoint Y, (z : Y) ∈ V := fun z ↦ by
      by_contra hzV
      exact absurd (one_le_coeff_toWeilDivisor_of_notMem_trivialOpen hC'_eff hzV) (hno z).not_ge
    have hbij : Function.Bijective (Y.presheaf.map V.leTop.op).hom := by
      refine ⟨fun a b hab ↦ ?_, fun r ↦ ?_⟩
      · apply Y.germToFunctionField_injective ⊤
        have hcomp : Y.germToFunctionField ⊤ =
            Y.presheaf.map V.leTop.op ≫ Y.germToFunctionField V := by
          ext x
          exact (Y.presheaf.germ_res_apply V.leTop (genericPoint Y) hηV x).symm
        rw [hcomp, CommRingCat.comp_apply, CommRingCat.comp_apply, hab]
      · let f := Y.germToFunctionField V r
        have hord : ∀ z : CodimensionOnePoint Y, (z : Y) ∈ (⊤ : Y.Opens) → 0 ≤ Y.ord f z.1 :=
          fun z _ ↦ (Scheme.mem_range_germToFunctionField_iff_forall_ord_nonneg (U := V) f).mp
            ⟨r, rfl⟩ z (hall_mem z)
        obtain ⟨s, hs⟩ :=
          (Scheme.mem_range_germToFunctionField_iff_forall_ord_nonneg (U := ⊤) f).mpr hord
        refine ⟨s, Y.germToFunctionField_injective V ?_⟩
        have hres : Y.germToFunctionField V ((Y.presheaf.map V.leTop.op) s) =
            Y.germToFunctionField ⊤ s :=
          Y.presheaf.germ_res_apply V.leTop (genericPoint Y) hηV s
        exact hres.trans hs
    have hfield_V : IsField Γ(Y, C'.trivialOpen) :=
      isField_of_ringEquiv hfield_top (RingEquiv.ofBijective _ hbij)
    have hbot : ∀ p : Spec Γ(Y, C'.trivialOpen), p.asIdeal = ⊥ := fun p ↦
      le_bot_iff.mp fun x hx ↦ by
        have hx0 : x = 0 := by
          by_contra hx0
          obtain ⟨y, hy⟩ := hfield_V.mul_inv_cancel hx0
          exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hx
            (isUnit_iff_exists_inv.mpr ⟨y, hy⟩))
        exact hx0 ▸ (⊥ : Ideal Γ(Y, C'.trivialOpen)).zero_mem
    have hpq : hV_aff.isoSpec.hom ⟨genericPoint Y, hηV⟩ =
        hV_aff.isoSpec.hom ⟨y₀.1, hy₀V⟩ :=
      PrimeSpectrum.ext ((hbot _).trans (hbot _).symm)
    have h1 : hV_aff.isoSpec.inv (hV_aff.isoSpec.hom ⟨genericPoint Y, hηV⟩) =
        ⟨genericPoint Y, hηV⟩ :=
      congrArg (fun g : V.toScheme ⟶ V.toScheme ↦ g ⟨genericPoint Y, hηV⟩)
        hV_aff.isoSpec.hom_inv_id
    have h2 : hV_aff.isoSpec.inv (hV_aff.isoSpec.hom ⟨y₀.1, hy₀V⟩) = ⟨y₀.1, hy₀V⟩ :=
      congrArg (fun g : V.toScheme ⟶ V.toScheme ↦ g ⟨y₀.1, hy₀V⟩)
        hV_aff.isoSpec.hom_inv_id
    have heq : (⟨genericPoint Y, hηV⟩ : V.toScheme) = ⟨y₀.1, hy₀V⟩ :=
      h1.symm.trans ((congrArg hV_aff.isoSpec.inv hpq).trans h2)
    have h0 : Order.coheight (genericPoint Y) = 0 := by
      have hdim0 : ringKrullDim (Y.presheaf.stalk (genericPoint Y)) = 0 :=
        ringKrullDim_eq_zero_of_isField (Field.toIsField Y.functionField)
      rw [ringKrullDim_stalk_eq_coheight] at hdim0
      exact WithBot.coe_injective hdim0
    have h1' : Order.coheight (genericPoint Y) = 1 :=
      (congrArg (fun p : V.toScheme ↦ Order.coheight p.1) heq).trans y₀.2
    exact absurd (h0.symm.trans h1') (by decide)
  obtain ⟨z₁, hz₁⟩ := hex_z₁
  have hlin0' : SchemeRealWeilDivisor.IsRLinearEquiv
      ((0 : ℝ) • WeilDivisor.toRealWeilDivisor (0 : Scheme.CartierDivisor Y).toWeilDivisor)
      (α • WeilDivisor.toRealWeilDivisor C'.toWeilDivisor + E) := by
    simpa using hlin0
  obtain ⟨m_B, m_H, u, _, hmB0, hmH_pos, hge⟩ :=
    exists_nat_mul_add_principal_ge_of_isRLinearEquiv 0 C' le_rfl hα hE hlin0'
  rw [hmB0 rfl, Nat.cast_zero, zero_smul, zero_add] at hge
  have hp_ord (z : CodimensionOnePoint Y) :
      ((WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul u)) z =
        Y.ord (u : Y.functionField) z.1 := by
    change WeilDivisor.coeff
      ((WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul u)) z = _
    rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
      SchemeWeilDivisor.orderAt_apply, toMul_ofMul]
  have hC'_nonneg : 0 ≤ C'.toWeilDivisor :=
    (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme C').mp hC'_eff
  have hu_nonneg : ∀ z : CodimensionOnePoint Y, (z : Y) ∈ (⊤ : Y.Opens) →
      0 ≤ Y.ord (u : Y.functionField) z.1 := fun z _ ↦ by
    have hz := hge z
    rw [hp_ord] at hz
    exact (mul_nonneg (Nat.cast_nonneg m_H) (hC'_nonneg z)).trans hz
  obtain ⟨r, hr⟩ :=
    (Scheme.mem_range_germToFunctionField_iff_forall_ord_nonneg (U := ⊤) (u : Y.functionField)).mpr
      hu_nonneg
  have hr_ne : r ≠ 0 := fun h0 ↦ u.ne_zero (hr.symm.trans (by rw [h0, map_zero]))
  obtain ⟨r', hrr'⟩ := hfield_top.mul_inv_cancel hr_ne
  let u_top : Γ(Y, ⊤)ˣ := Units.mkOfMulEqOne r r' hrr'
  have hord0 : Y.ord (u : Y.functionField) z₁.1 = 0 :=
    (Scheme.mem_range_regularUnitToFunctionField_iff_forall_ord_eq_zero (U := ⊤) u).mp
      ⟨u_top, hr⟩ z₁ trivial
  have hz₁_ge := hge z₁
  rw [hp_ord, hord0] at hz₁_ge
  have hmH_ge : (1 : ℤ) ≤ (m_H : ℤ) := Nat.one_le_cast.mpr hmH_pos
  have h1_le : (1 : ℤ) ≤ ((m_H : ℤ) • C'.toWeilDivisor) z₁ := by
    change (1 : ℤ) ≤ (m_H : ℤ) * C'.toWeilDivisor z₁
    nlinarith
  omega⟩

end ZeroBigCollapse

/-! ### Part 4: Generic Birationality of Twisted Projective Morphisms -/

section GenericBirationalToProjectiveSpace

private lemma eqToIso_opens_inv_ι {X : Scheme.{u}} {U₁ U₂ : X.Opens} (h : U₁ = U₂) :
    (eqToIso (congrArg Scheme.Opens.toScheme h)).inv ≫ U₁.ι = U₂.ι := by
  cases h; simp

private lemma isIso_opens_toSpecΓ {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    IsIso U.toSpecΓ := by
  rw [← hU.isoSpec_hom]; infer_instance

private lemma appLE_congr_hom {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂)
    (U : Y.Opens) (V : X.Opens) (e₁ : V ≤ f₁ ⁻¹ᵁ U) (e₂ : V ≤ f₂ ⁻¹ᵁ U) :
    f₁.appLE U V e₁ = f₂.appLE U V e₂ := by
  cases h; rfl

private lemma surjective_projectiveSpaceChartHom_of_isClosedImmersion {k : Type u} [CommRing k]
    {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of k))] {d : ℕ} (L : InvertibleSheaf Y)
    (t : Fin (d + 1) → Γ(L.obj, ⊤)) (ht : L.IsGeneratingSectionFamily t)
    [IsClosedImmersion (L.toProjectiveSpace k t ht)] (j₀ : Fin (d + 1)) :
    IsAffineOpen (L.obj.nonvanishingLocus (t j₀)) ∧
      Function.Surjective (L.projectiveSpaceChartHom k t j₀) := by
  let ι := L.toProjectiveSpace k t ht
  let W := projectiveSpaceBasicOpen k d j₀
  let V := L.obj.nonvanishingLocus (t j₀)
  have hpre : ι ⁻¹ᵁ W = V := L.toProjectiveSpace_preimage_basicOpen t ht j₀
  have haff : IsAffineOpen V :=
    hpre ▸ (isAffineOpen_projectiveSpaceBasicOpen k d j₀).preimage ι
  have : IsIso V.toSpecΓ := isIso_opens_toSpecΓ haff
  have hres_eq : ι.resLE W V hpre.ge =
      (eqToIso (congrArg Scheme.Opens.toScheme hpre)).inv ≫ (ι ∣_ W) := by
    rw [← cancel_mono W.ι, Scheme.Hom.resLE_comp_ι, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, eqToIso_opens_inv_ι hpre]
  have : IsClosedImmersion (ι.resLE W V hpre.ge) := by rw [hres_eq]; infer_instance
  have hspec_eq : Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom k t j₀)) =
      inv V.toSpecΓ ≫ ι.resLE W V hpre.ge ≫ (projectiveSpaceChartIsoSpec k d j₀).hom := by
    rw [L.resLE_toProjectiveSpace_comp_chartIsoSpec t ht j₀, IsIso.inv_hom_id_assoc]
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom k t j₀))) := by
    rw [hspec_eq]; infer_instance
  have hsurj := (IsClosedImmersion.isAffine_surjective_of_isAffine
    (Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom k t j₀)))).2
  refine ⟨haff, fun y ↦ ?_⟩
  have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (L.projectiveSpaceChartHom k t j₀))
  obtain ⟨x, hx⟩ := hsurj ((Scheme.ΓSpecIso (.of Γ(Y, V))).inv y)
  refine ⟨(Scheme.ΓSpecIso (.of (MvPolynomial (Fin d) k))).hom x, ?_⟩
  have hx' := congrArg (Scheme.ΓSpecIso (.of Γ(Y, V))).hom hx
  rw [Iso.inv_hom_id_apply] at hx'
  exact (ConcreteCategory.congr_hom hnat x).symm.trans hx'

private lemma sectionRatio_toProjectiveSpace_eq_appLE (k : Type u) [CommRing k]
    {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of k))] {N : ℕ} (G : InvertibleSheaf Y)
    (w : Fin (N + 1) → Γ(G.obj, ⊤)) (hw : G.IsGeneratingSectionFamily w) (k₀ m : Fin (N + 1)) :
    let ψ := G.toProjectiveSpace k w hw
    let L₁ := projectiveSpaceTwistingOne k N
    let Z := projectiveSpaceCoordSection k N
    have hle : G.obj.nonvanishingLocus (w k₀) ≤ ψ ⁻¹ᵁ L₁.obj.nonvanishingLocus (Z k₀) := by
      rw [nonvanishingLocus_projectiveSpaceCoordSection,
        G.toProjectiveSpace_preimage_basicOpen w hw k₀]
    G.sectionRatio (w k₀) (w m) le_rfl =
      ψ.appLE (L₁.obj.nonvanishingLocus (Z k₀)) (G.obj.nonvanishingLocus (w k₀)) hle
        (L₁.sectionRatio (Z k₀) (Z m) le_rfl) := by
  intro ψ L₁ Z hle
  symm
  let U := G.obj.nonvanishingLocus (w k₀)
  let V := L₁.obj.nonvanishingLocus (Z k₀)
  let η := G.pullbackTwistingIsoOfToProjectiveSpace k w hw
  let φ_mod : (Scheme.Modules.pullback ψ).obj L₁.obj ⟶ G.obj := η.hom.hom
  refine G.eq_sectionRatio_of_smul_eq (w k₀) (w m) le_rfl ?_
  have hw_eq (i : Fin (N + 1)) : w i = φ_mod.app ⊤
      (ψ.pullbackSectionsLE L₁.obj ⊤ ⊤ ψ.preimage_top.ge (Z i)) :=
    (G.pullbackTwistingIsoOfToProjectiveSpace_hom_app_top w hw i).symm
  have hres_pb (i : Fin (N + 1)) :
      G.obj.presheaf.map U.leTop.op (w i) =
        φ_mod.app U (ψ.pullbackSectionsLE L₁.obj V U hle
          (L₁.obj.presheaf.map V.leTop.op (Z i))) := by
    rw [hw_eq i]
    have hnat := ConcreteCategory.congr_hom (φ_mod.mapPresheaf.naturality U.leTop.op)
      (ψ.pullbackSectionsLE L₁.obj ⊤ ⊤ ψ.preimage_top.ge (Z i))
    refine hnat.symm.trans ?_
    change φ_mod.app U (((Scheme.Modules.pullback ψ).obj L₁.obj).presheaf.map U.leTop.op
      (ψ.pullbackSectionsLE L₁.obj ⊤ ⊤ ψ.preimage_top.ge (Z i))) = _
    congr 1
    rw [ψ.pullbackSectionsLE_map L₁.obj ⊤ U (hle.trans (ψ.preimage_mono le_top)) V.leTop hle (Z i),
      Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
      ← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) _]
  change ψ.appLE V U hle (L₁.sectionRatio (Z k₀) (Z m) le_rfl) •
    G.obj.presheaf.map U.leTop.op (w k₀) = G.obj.presheaf.map U.leTop.op (w m)
  rw [hres_pb k₀, hres_pb m, ← φ_mod.app_smul, ← map_smulₛₗ, L₁.sectionRatio_smul]

/-- **Generic Birationality of Twisted Projective Morphisms**: if $Y$ is a proper integral scheme
over a field $k$, $\mathcal{L}_H$ is very ample over $k$, $\mathcal{L}_E$ admits a global section
$s_E$ nonvanishing at the generic point $\eta_Y$, and $\mathcal{L}_H \otimes \mathcal{L}_E$ is
globally generated, there exists a $k$-morphism $\psi_0 \colon Y \to \mathbb{P}^N_k$ pulling back
$[\mathcal{O}_{\mathbb{P}^N_k}(1)]$ to $[\mathcal{L}_H \otimes \mathcal{L}_E]$ such that every
dominant factorization $Y \xrightarrow{p_0} Z_0 \xrightarrow{g_0} \mathbb{P}^N_k$ through an
integral scheme $Z_0$ induces an isomorphism $K(Z_0) \xrightarrow{\sim} K(Y)$. -/
theorem exists_twisted_toProjectiveSpace_generic_birational (k : Type u) [Field k]
    {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsProper (Y ↘ Spec (.of k))]
    (L_H L_E : InvertibleSheaf Y) (hVA : L_H.IsVeryAmple k)
    (s_E : Γ(L_E.obj, ⊤)) (hs_E : genericPoint Y ∈ L_E.obj.nonvanishingLocus s_E)
    (hGG : (L_H.tensorProduct L_E).IsGloballyGenerated) :
    ∃ (N : ℕ) (ψ₀ : Y ⟶ projectiveSpace k N) (_ : ψ₀.IsOver (Spec (.of k))),
      LineBundleClass.pullback ψ₀ (LineBundleClass.mk (projectiveSpaceTwistingOne k N)) =
        LineBundleClass.mk (L_H.tensorProduct L_E) ∧
      ∀ {Z₀ : Scheme.{u}} [IsIntegral Z₀] (p₀ : Y ⟶ Z₀) [IsDominant p₀]
        (g₀ : Z₀ ⟶ projectiveSpace k N), p₀ ≫ g₀ = ψ₀ → IsIso p₀.functionFieldMap := by
  obtain ⟨d, t, ht, hcl_ι⟩ :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion_toProjectiveSpace k).mp hVA
  have : CompactSpace Y := (quasiCompact_iff_compactSpace (Y ↘ Spec (.of k))).mp inferInstance
  let G := L_H.tensorProduct L_E
  obtain ⟨q, s, hs⟩ := hGG.exists_fin_isGeneratingSectionFamily
  let N : ℕ := d + q + 1
  let eFin : Fin ((d + 1) + (q + 1)) ≃ Fin (N + 1) := finCongr (by omega)
  let w : Fin (N + 1) → Γ(G.obj, ⊤) := fun m ↦
    Fin.addCases (fun j : Fin (d + 1) ↦ InvertibleSheaf.tmulSection L_H L_E ⊤ (t j) s_E) s
      (eFin.symm m)
  have hw : G.IsGeneratingSectionFamily w := by
    rw [InvertibleSheaf.isGeneratingSectionFamily_iff_forall]
    intro y
    obtain ⟨l, hl⟩ := (InvertibleSheaf.isGeneratingSectionFamily_iff_forall G s).mp hs y
    refine ⟨eFin (Fin.natAdd (d + 1) l), ?_⟩
    simpa [w, Equiv.symm_apply_apply] using hl
  let ψ₀ : Y ⟶ projectiveSpace k N := G.toProjectiveSpace k w hw
  have hcls_ψ₀ : LineBundleClass.pullback ψ₀
      (LineBundleClass.mk (projectiveSpaceTwistingOne k N)) = LineBundleClass.mk G := by
    rw [LineBundleClass.pullback_mk]
    exact LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(SheafOfModules.isInvertible Y).ι.mapIso
        (G.pullbackTwistingIsoOfToProjectiveSpace k w hw)⟩
  refine ⟨N, ψ₀, inferInstance, hcls_ψ₀, ?_⟩
  intro Z₀ _ p₀ _ g₀ hp₀g₀
  obtain ⟨j₀, hj₀⟩ :=
    (InvertibleSheaf.isGeneratingSectionFamily_iff_forall L_H t).mp ht (genericPoint Y)
  obtain ⟨hV_aff, hsurj_H⟩ :=
    surjective_projectiveSpaceChartHom_of_isClosedImmersion (k := k) L_H t ht j₀
  let V_Y := L_H.obj.nonvanishingLocus (t j₀)
  let k₀ : Fin (N + 1) := eFin (Fin.castAdd (q + 1) j₀)
  have hwk₀ : w k₀ = InvertibleSheaf.tmulSection L_H L_E ⊤ (t j₀) s_E := by
    simp [w, k₀, Equiv.symm_apply_apply]
  let U_Y := G.obj.nonvanishingLocus (w k₀)
  have hU_eq : U_Y = V_Y ⊓ L_E.obj.nonvanishingLocus s_E := by
    change G.obj.nonvanishingLocus (w k₀) = _
    rw [hwk₀]
    exact InvertibleSheaf.nonvanishingLocus_tmulSection L_H L_E ⊤ (t j₀) s_E
  have hUV : U_Y ≤ V_Y := hU_eq.le.trans inf_le_left
  have hηU : genericPoint Y ∈ U_Y := hU_eq ▸ ⟨hj₀, hs_E⟩
  have : Nonempty U_Y := ⟨⟨genericPoint Y, hηU⟩⟩
  have : Nonempty V_Y := ⟨⟨genericPoint Y, hj₀⟩⟩
  let W_P := (projectiveSpaceTwistingOne k N).obj.nonvanishingLocus
    (projectiveSpaceCoordSection k N k₀)
  let W_Z₀ : Z₀.Opens := g₀ ⁻¹ᵁ W_P
  have hU_le_ψ : U_Y ≤ ψ₀ ⁻¹ᵁ W_P := by
    dsimp only [W_P]
    rw [nonvanishingLocus_projectiveSpaceCoordSection,
      G.toProjectiveSpace_preimage_basicOpen w hw k₀]
  have hU_le_p₀ : U_Y ≤ p₀ ⁻¹ᵁ W_Z₀ := by
    change U_Y ≤ (p₀ ≫ g₀) ⁻¹ᵁ W_P
    rwa [hp₀g₀]
  have hηZ₀ : genericPoint Z₀ ∈ W_Z₀ := by
    rw [← p₀.genericPoint_eq_of_isDominant]
    exact hU_le_p₀ hηU
  have : Nonempty W_Z₀ := ⟨⟨genericPoint Z₀, hηZ₀⟩⟩
  have hcomp_appLE (x_P : Γ(projectiveSpace k N, W_P)) :
      p₀.appLE W_Z₀ U_Y hU_le_p₀ (g₀.app W_P x_P) = ψ₀.appLE W_P U_Y hU_le_ψ x_P := by
    have h1 : p₀.appLE W_Z₀ U_Y hU_le_p₀ (g₀.app W_P x_P) =
        (p₀ ≫ g₀).appLE W_P U_Y hU_le_p₀ x_P := by
      rw [Scheme.Hom.comp_appLE p₀ g₀ W_P U_Y hU_le_p₀, CommRingCat.comp_apply]
    exact h1.trans (ConcreteCategory.congr_hom
      (appLE_congr_hom hp₀g₀ W_P U_Y hU_le_p₀ hU_le_ψ) x_P)
  have hratio_eq (m : Fin d) :
      Y.presheaf.map (homOfLE hUV).op
        (L_H.sectionRatio (t j₀) (t (j₀.succAbove m)) le_rfl) =
      G.sectionRatio (w k₀) (w (eFin (Fin.castAdd (q + 1) (j₀.succAbove m)))) le_rfl := by
    refine G.eq_sectionRatio_of_smul_eq _ _ le_rfl ?_
    have hw_m : w (eFin (Fin.castAdd (q + 1) (j₀.succAbove m))) =
        InvertibleSheaf.tmulSection L_H L_E ⊤ (t (j₀.succAbove m)) s_E := by
      simp [w, Equiv.symm_apply_apply]
    change Y.presheaf.map (homOfLE hUV).op (L_H.sectionRatio (t j₀) (t (j₀.succAbove m)) le_rfl) •
      (L_H.tensorProduct L_E).obj.presheaf.map U_Y.leTop.op (w k₀) =
      (L_H.tensorProduct L_E).obj.presheaf.map U_Y.leTop.op
        (w (eFin (Fin.castAdd (q + 1) (j₀.succAbove m))))
    rw [L_H.sectionRatio_res (t j₀) (t (j₀.succAbove m)) le_rfl (homOfLE hUV),
      hwk₀, hw_m, InvertibleSheaf.map_tmulSection, InvertibleSheaf.map_tmulSection,
      ← InvertibleSheaf.tmulSection_smul_left, L_H.sectionRatio_smul]
  have hmem_range_V (a : Γ(Y, V_Y)) :
      Y.germToFunctionField V_Y a ∈ p₀.functionFieldMap.hom.range := by
    obtain ⟨P_poly, rfl⟩ := hsurj_H a
    have hres_mem : Y.presheaf.map (homOfLE hUV).op
        (L_H.projectiveSpaceChartHom k t j₀ P_poly) ∈
        (p₀.appLE W_Z₀ U_Y hU_le_p₀).hom.range := by
      let ψ_hom : MvPolynomial (Fin d) k →+* Γ(Y, U_Y) :=
        (Y.presheaf.map (homOfLE hUV).op).hom.comp (L_H.projectiveSpaceChartHom k t j₀)
      change ψ_hom P_poly ∈ (p₀.appLE W_Z₀ U_Y hU_le_p₀).hom.range
      induction P_poly using MvPolynomial.induction_on with
      | C c =>
        let c_P : Γ(projectiveSpace k N, W_P) :=
          ((projectiveSpace k N).baseRingToStructurePresheaf k).app (op W_P) c
        refine ⟨g₀.app W_P c_P, ?_⟩
        change p₀.appLE W_Z₀ U_Y hU_le_p₀ (g₀.app W_P c_P) =
          Y.presheaf.map (homOfLE hUV).op (L_H.projectiveSpaceChartHom k t j₀ (MvPolynomial.C c))
        rw [InvertibleSheaf.projectiveSpaceChartHom_C, hcomp_appLE c_P]
        have hψ_base := Scheme.Modules.app_baseRingToStructurePresheaf k ψ₀ W_P c
        have hnat₁ : (Y.baseRingToStructurePresheaf k).app (op U_Y) c =
            Y.presheaf.map (homOfLE hU_le_ψ).op
              ((Y.baseRingToStructurePresheaf k).app (op (ψ₀ ⁻¹ᵁ W_P)) c) :=
          ConcreteCategory.congr_hom
            ((Y.baseRingToStructurePresheaf k).naturality (homOfLE hU_le_ψ).op) c
        have hnat₂ : (Y.baseRingToStructurePresheaf k).app (op U_Y) c =
            Y.presheaf.map (homOfLE hUV).op
              ((Y.baseRingToStructurePresheaf k).app (op V_Y) c) :=
          ConcreteCategory.congr_hom
            ((Y.baseRingToStructurePresheaf k).naturality (homOfLE hUV).op) c
        have hlhs : ψ₀.appLE W_P U_Y hU_le_ψ c_P =
            (Y.baseRingToStructurePresheaf k).app (op U_Y) c := by
          rw [Scheme.Hom.appLE, CommRingCat.comp_apply,
            show ψ₀.app W_P c_P = (Y.baseRingToStructurePresheaf k).app (op (ψ₀ ⁻¹ᵁ W_P)) c from
              hψ_base,
            ← hnat₁]
        exact hlhs.trans hnat₂
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add]
        exact Subring.add_mem _ h₁ h₂
      | mul_X p₁ m h₁ =>
        rw [map_mul]
        refine Subring.mul_mem _ h₁ ?_
        let k' := eFin (Fin.castAdd (q + 1) (j₀.succAbove m))
        let r_P := (projectiveSpaceTwistingOne k N).sectionRatio
          (projectiveSpaceCoordSection k N k₀) (projectiveSpaceCoordSection k N k') le_rfl
        refine ⟨g₀.app W_P r_P, ?_⟩
        change p₀.appLE W_Z₀ U_Y hU_le_p₀ (g₀.app W_P r_P) =
          Y.presheaf.map (homOfLE hUV).op
            (L_H.projectiveSpaceChartHom k t j₀ (MvPolynomial.X m))
        rw [InvertibleSheaf.projectiveSpaceChartHom_X, hratio_eq m,
          sectionRatio_toProjectiveSpace_eq_appLE k G w hw k₀ k', hcomp_appLE r_P]
    obtain ⟨b_Z, hb_Z⟩ := hres_mem
    refine ⟨Z₀.germToFunctionField W_Z₀ b_Z, ?_⟩
    have hff := ConcreteCategory.congr_hom (p₀.germToFunctionField_functionFieldMap W_Z₀) b_Z
    simp only [CommRingCat.comp_apply] at hff
    rw [hff]
    have h1 : Y.germToFunctionField (p₀ ⁻¹ᵁ W_Z₀) (p₀.app W_Z₀ b_Z) =
        Y.germToFunctionField U_Y (p₀.appLE W_Z₀ U_Y hU_le_p₀ b_Z) := by
      rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
      exact (Y.presheaf.germ_res_apply (homOfLE hU_le_p₀) (genericPoint Y) hηU _).symm
    have h2 : Y.germToFunctionField U_Y
          (Y.presheaf.map (homOfLE hUV).op (L_H.projectiveSpaceChartHom k t j₀ P_poly)) =
        Y.germToFunctionField V_Y (L_H.projectiveSpaceChartHom k t j₀ P_poly) :=
      Y.presheaf.germ_res_apply (homOfLE hUV) (genericPoint Y) hηU _
    exact h1.trans ((congrArg (Y.germToFunctionField U_Y).hom hb_Z).trans h2)
  have : IsFractionRing Γ(Y, V_Y) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y V_Y hV_aff
  refine (ConcreteCategory.isIso_iff_bijective p₀.functionFieldMap).mpr
    ⟨p₀.functionFieldMap.hom.injective, fun q_Y ↦ ?_⟩
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(Y, V_Y)) q_Y
  obtain ⟨z_a, hza⟩ := hmem_range_V a
  obtain ⟨z_b, hzb⟩ := hmem_range_V b.1
  have hb_ne : Y.germToFunctionField V_Y b.1 ≠ 0 := fun h0 ↦
    nonZeroDivisors.ne_zero b.2 (Y.germToFunctionField_injective V_Y (h0.trans (map_zero _).symm))
  refine ⟨z_a * z_b⁻¹, ?_⟩
  have hqb : q_Y * Y.germToFunctionField V_Y b.1 = Y.germToFunctionField V_Y a := hab
  rw [map_mul, map_inv₀, hza, hzb, ← hqb, mul_assoc, mul_inv_cancel₀ hb_ne, mul_one]

/-- Any dominant $S$-morphism $p_0 \colon Y \to Z_0$ between integral schemes separated over a base
scheme $S$, with $Y$ locally of finite type over $S$, is birational whenever its induced
function-field homomorphism $K(Z_0) \to K(Y)$ is an isomorphism. -/
theorem isBirational_of_isIso_functionFieldMap {S Y Z₀ : Scheme.{u}}
    [Scheme.Over Y S] [Scheme.Over Z₀ S]
    [IsIntegral Y] [IsIntegral Z₀]
    [IsSeparated (Y ↘ S)] [IsSeparated (Z₀ ↘ S)] [LocallyOfFiniteType (Y ↘ S)]
    (p₀ : Y ⟶ Z₀) [p₀.IsOver S] [IsDominant p₀] [IsIso p₀.functionFieldMap] :
    IsBirational p₀ := by
  let ψ : Spec Z₀.functionField ⟶ Y :=
    Spec.map (inv p₀.functionFieldMap) ≫ Y.fromSpecStalk (genericPoint Y)
  have hψp₀ : ψ ≫ p₀ = Z₀.fromSpecStalk (genericPoint Z₀) := by
    dsimp only [ψ]
    rw [Category.assoc, ← p₀.SpecMap_functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc,
      IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  have hψ_over : ψ ≫ (Y ↘ S) = Z₀.fromSpecStalk (genericPoint Z₀) ≫ (Z₀ ↘ S) := by
    rw [← CategoryTheory.comp_over p₀ S, ← Category.assoc, hψp₀]
  let g : Z₀.PartialMap Y := Scheme.PartialMap.ofFromSpecStalk (Z₀ ↘ S) (Y ↘ S) ψ hψ_over
  let U₀ : Z₀.Opens := g.domain
  have hU₀ : Dense (U₀ : Set Z₀) := g.dense_domain
  have hg_over : g.IsOver (Z₀ ↘ S) (Y ↘ S) :=
    ⟨Scheme.PartialMap.ofFromSpecStalk_comp (Z₀ ↘ S) (Y ↘ S) ψ hψ_over⟩
  have hg_ff : g.fromFunctionField = ψ :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk (Z₀ ↘ S) (Y ↘ S) ψ hψ_over
  let idZ₀ : Z₀ ⟶ Z₀ := 𝟙 Z₀
  have hcomp_id : (g.compHom p₀).equiv idZ₀.toPartialMap := by
    rw [← Scheme.PartialMap.toRationalMap_eq_iff]
    refine Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_
    rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.RationalMap.fromFunctionField_toRationalMap]
    have hl : (g.compHom p₀).fromFunctionField = ψ ≫ p₀ := by
      dsimp only [Scheme.PartialMap.fromFunctionField]
      rw [Scheme.PartialMap.fromSpecStalkOfMem_compHom]
      exact congrArg (· ≫ p₀) hg_ff
    have hr : idZ₀.toPartialMap.fromFunctionField = Z₀.fromSpecStalk (genericPoint Z₀) := by
      dsimp only [Scheme.PartialMap.fromFunctionField]
      exact (Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap idZ₀ (genericPoint Z₀)).trans
        (Category.comp_id _)
    exact hl.trans (hψp₀.trans hr.symm)
  have hghom_p₀ : g.hom ≫ p₀ = U₀.ι := by
    have : (g.compHom p₀).IsOver (Z₀ ↘ S) (Z₀ ↘ S) :=
      hg_over.compHom (CategoryTheory.comp_over p₀ S)
    have h1 := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (Z₀ ↘ S) (Z₀ ↘ S)
      (f := g.compHom p₀) (g := idZ₀) (Category.id_comp _)).mp hcomp_id
    change (g.compHom p₀).hom = (g.compHom p₀).domain.ι ≫ 𝟙 Z₀ at h1
    rwa [Category.comp_id] at h1
  let V₀ : Y.Opens := p₀ ⁻¹ᵁ U₀
  have hηZ₀ : genericPoint Z₀ ∈ U₀ :=
    Scheme.PartialMap.mem_domain_ofFromSpecStalk (Z₀ ↘ S) (Y ↘ S) ψ hψ_over
  have hηY : genericPoint Y ∈ V₀ := by
    change p₀ (genericPoint Y) ∈ U₀
    rwa [p₀.genericPoint_eq_of_isDominant]
  have hV₀ : Dense (V₀ : Set Y) := V₀.2.dense ⟨genericPoint Y, hηY⟩
  have hrange : Set.range g.hom ⊆ Set.range V₀.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨u, rfl⟩
    change p₀ (g.hom u) ∈ U₀
    have hu : (g.hom ≫ p₀) u = U₀.ι u := congrArg (fun m : U₀.toScheme ⟶ Z₀ ↦ m u) hghom_p₀
    exact hu.symm ▸ u.2
  let q₀ : U₀.toScheme ⟶ V₀.toScheme := IsOpenImmersion.lift V₀.ι g.hom hrange
  have hq₀_fac : q₀ ≫ V₀.ι = g.hom := IsOpenImmersion.lift_fac V₀.ι g.hom hrange
  have hqp : q₀ ≫ (p₀ ∣_ U₀) = 𝟙 U₀.toScheme := by
    rw [← cancel_mono U₀.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hq₀_fac,
      hghom_p₀, Category.id_comp]
  let h_pm : Y.PartialMap Y := ⟨V₀, hV₀, (p₀ ∣_ U₀) ≫ g.hom⟩
  have hg_ov : g.hom ≫ (Y ↘ S) = U₀.ι ≫ (Z₀ ↘ S) := hg_over.1
  have hh_over : h_pm.IsOver (Y ↘ S) (Y ↘ S) := by
    refine ⟨?_⟩
    change ((p₀ ∣_ U₀) ≫ g.hom) ≫ (Y ↘ S) = V₀.ι ≫ (Y ↘ S)
    rw [Category.assoc, hg_ov, ← Category.assoc, morphismRestrict_ι, Category.assoc,
      CategoryTheory.comp_over p₀ S]
  let idY : Y ⟶ Y := 𝟙 Y
  have hh_eq : h_pm.equiv idY.toPartialMap := by
    rw [← Scheme.PartialMap.toRationalMap_eq_iff]
    refine Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_
    rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.RationalMap.fromFunctionField_toRationalMap]
    have hr : idY.toPartialMap.fromFunctionField = Y.fromSpecStalk (genericPoint Y) := by
      dsimp only [Scheme.PartialMap.fromFunctionField]
      exact (Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap idY (genericPoint Y)).trans
        (Category.comp_id _)
    rw [hr]
    change (V₀.fromSpecStalkOfMem (genericPoint Y) _ ≫ (p₀ ∣_ U₀) ≫ g.hom) =
      Y.fromSpecStalk (genericPoint Y)
    have hV_stalk : V₀.fromSpecStalkOfMem (genericPoint Y)
        ((genericPoint_specializes _).mem_open V₀.2 hV₀.nonempty.choose_spec) ≫ (p₀ ∣_ U₀) =
        Spec.map p₀.functionFieldMap ≫ U₀.fromSpecStalkOfMem (genericPoint Z₀) hηZ₀ := by
      rw [← cancel_mono U₀.ι, Category.assoc, morphismRestrict_ι,
        Scheme.Opens.fromSpecStalkOfMem_ι_assoc, Category.assoc,
        Scheme.Opens.fromSpecStalkOfMem_ι, p₀.SpecMap_functionFieldMap_fromSpecStalk]
    rw [← Category.assoc, hV_stalk, Category.assoc]
    have hg_mem : U₀.fromSpecStalkOfMem (genericPoint Z₀) hηZ₀ ≫ g.hom = ψ := hg_ff
    rw [hg_mem]
    dsimp only [ψ]
    rw [← Spec.map_comp_assoc, IsIso.inv_hom_id, Spec.map_id, Category.id_comp]
  have hpg : (p₀ ∣_ U₀) ≫ g.hom = V₀.ι := by
    have h1 := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (Y ↘ S) (Y ↘ S)
      (f := h_pm) (g := idY) (Category.id_comp _)).mp hh_eq
    change h_pm.hom = V₀.ι ≫ 𝟙 Y at h1
    rwa [Category.comp_id] at h1
  have hpq : (p₀ ∣_ U₀) ≫ q₀ = 𝟙 V₀.toScheme := by
    rw [← cancel_mono V₀.ι, Category.assoc, hq₀_fac, hpg, Category.id_comp]
  exact ⟨U₀, hU₀, hV₀, ⟨⟨q₀, hpq, hqp⟩⟩⟩

end GenericBirationalToProjectiveSpace

end

end AlgebraicGeometry
