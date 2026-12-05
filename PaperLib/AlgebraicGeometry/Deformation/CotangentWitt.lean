module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.WittVector.Verschiebung
public import TauCeti.RingTheory.Extension.SquareZero.Basic

import Mathlib.RingTheory.WittVector.Identities

/-!
# Illusie Cotangent Obstructions, Frobenius Differentials, and Length-Two Witt Extensions

This module develops Illusie's algebraic cotangent morphism-lifting obstruction and its vanishing
criterion, the Hom-tensor base-change linear equivalence along `IsBaseChange`, vanishing of
derivations and Kähler differentials on $p$-th powers and along characteristic-$p$ Frobenius
morphisms, the derivation-torsor bijection on algebra-lift fibers of arbitrary square-zero
extensions (`TauCeti.SquareZeroExtension`), and the canonical length-two Witt square-zero
$\mathbb{Z}$-algebra extension $0 \to F_* S \xrightarrow{V} W_2(S) \xrightarrow{R_W} S \to 0$.

## Main declarations

* `Algebra.cotangentLiftObstruction`, `Algebra.cotangentLiftObstructionClass`,
  `Algebra.cotangentLiftObstructionClass_congr`,
  `Algebra.cotangentLiftObstructionClass_eq_zero_iff`,
  `Algebra.cotangentSectionObstruction_eq_of_df_eq_zero`,
  `Algebra.cotangentLiftObstructionClass_evenIdeal_id_ne_zero`,
  `Algebra.nontrivial_cotangentLiftObstructionQuotient_evenIdeal`, and
  `Algebra.exists_ne_zero_cotangentLiftObstructionClass_evenIdeal_eq_zero`: Illusie's cotangent
  lift obstruction map and residue class, torsor shift identities, vanishing criterion, source-lift
  independence when $df = 0$, and non-degenerate obstructed and unobstructed arithmetic witnesses
  over $\mathbb{Z}$.
* `IsBaseChange.liftLinearEquiv`: the $R'$-linear Hom-tensor adjunction isomorphism
  $\mathrm{Hom}_R(L, M') \simeq_{R'} \mathrm{Hom}_{R'}(L', M')$ associated to `IsBaseChange R' j`.
* `Derivation.apply_pow_charP`, `KaehlerDifferential.D_pow_charP`,
  `KaehlerDifferential.map_eq_zero_of_forall_exists_pow_charP`,
  `TruncatedWittVector.FrobeniusTwist`, `KaehlerDifferential.map_frobenius_eq_zero`, and
  `KaehlerDifferential.mapBaseChange_frobenius_eq_zero`: Frobenius-twisted commutative rings
  $F_* S$ and vanishing of derivations and Kähler differentials on $p$-th powers and Frobenius
  pullbacks.
* `SquareZeroExtension.algLiftFiberEquiv`: bijection between `Derivation A P₀ M` and the
  fiber of $A$-algebra lifts of $P_0 \to B$ into a square-zero extension `E` around a base lift.
* `TruncatedWittVector.coeffZeroHom`, `TruncatedWittVector.coeffZeroHom_surjective`,
  `TruncatedWittVector.verschiebungOne`, `TruncatedWittVector.verschiebungOne_injective`,
  `TruncatedWittVector.exact_verschiebungOne_coeffZeroHom`,
  `TruncatedWittVector.mul_verschiebungOne_charP`,
  `TruncatedWittVector.ker_coeffZeroHom_sq_eq_bot`,
  `TruncatedWittVector.wittTwoSquareZeroExtension`, `TruncatedWittVector.wittAlgLiftFiberEquiv`,
  `TruncatedWittVector.isEmpty_splitting_wittTwo_zmod`, and
  `TruncatedWittVector.nontrivial_wittAlgLiftFiber_polynomial`: the length-two Witt square-zero
  $\mathbb{Z}$-algebra extension $W_2(S) \twoheadrightarrow S$, its derivation-torsor lift fibers,
  non-splitting over $\mathbb{Z}/p\mathbb{Z}$, and nontrivial polynomial lift fibers.
-/

@[expose] public section

open scoped TensorProduct

section CotangentLiftingObstructions

namespace Algebra

section ObstructionMap

variable {S : Type*} [CommRing S] {A : Type*} [CommRing A] [Algebra S A] (I : Ideal A)
  {J E' Ω Ω' : Type*}
  [AddCommGroup J] [Module S J] [AddCommGroup E'] [Module S E']
  [AddCommGroup Ω] [Module S Ω] [AddCommGroup Ω'] [Module S Ω']
  (iY : J →ₗ[S] E') (hY : E' →ₗ[S] Ω')
  (hiY : Function.Injective iY) (hexY : Function.Exact iY hY)
  (cX : I.Cotangent →ₗ[S] Ω)

/-- Given an exact $S$-linear sequence $J \xrightarrow{i_Y} E' \xrightarrow{h_Y} \Omega'$ with
$i_Y$ injective (`Function.Injective iY`, `Function.Exact iY hY`), a conormal-to-cotangent map
$c_X : I / I^2 \to_S \Omega$, and $D_0 : \Omega \to_S E'$ sending $\mathrm{im}(c_X)$ into
$\ker(h_Y)$, `cotangentLiftObstruction` is the unique $S$-linear homomorphism $I / I^2 \to_S J$
satisfying $i_Y \circ \mathrm{ob} = D_0 \circ c_X$. -/
noncomputable def cotangentLiftObstruction (D₀ : Ω →ₗ[S] E')
    (hker : ∀ x, D₀ (cX x) ∈ LinearMap.ker hY) : I.Cotangent →ₗ[S] J :=
  (LinearEquiv.ofInjective iY hiY).symm.toLinearMap.comp
    ((D₀.comp cX).codRestrict (LinearMap.range iY) fun x ↦ hexY.linearMap_ker_eq ▸ hker x)

/-- Explicit formula for `cotangentLiftObstruction`. -/
theorem cotangentLiftObstruction_def (D₀ : Ω →ₗ[S] E')
    (hker : ∀ x, D₀ (cX x) ∈ LinearMap.ker hY) :
    cotangentLiftObstruction I iY hY hiY hexY cX D₀ hker =
      (LinearEquiv.ofInjective iY hiY).symm.toLinearMap.comp
        ((D₀.comp cX).codRestrict (LinearMap.range iY) fun x ↦ hexY.linearMap_ker_eq ▸ hker x) :=
  rfl

/-- Composing `cotangentLiftObstruction` with `iY` recovers `D₀.comp cX`. -/
@[simp, grind =]
theorem iY_comp_cotangentLiftObstruction (D₀ : Ω →ₗ[S] E')
    {hker : ∀ x, D₀ (cX x) ∈ LinearMap.ker hY} :
    iY.comp (cotangentLiftObstruction I iY hY hiY hexY cX D₀ hker) = D₀.comp cX := by
  ext x
  exact congrArg Subtype.val ((LinearEquiv.ofInjective iY hiY).apply_symm_apply
    ⟨D₀ (cX x), hexY.linearMap_ker_eq ▸ hker x⟩)

/-- Pointwise defining equation `iY (cotangentLiftObstruction ... x) = D₀ (cX x)`. -/
@[simp, grind =]
theorem iY_cotangentLiftObstruction_apply (D₀ : Ω →ₗ[S] E')
    {hker : ∀ x, D₀ (cX x) ∈ LinearMap.ker hY} (x : I.Cotangent) :
    iY (cotangentLiftObstruction I iY hY hiY hexY cX D₀ hker x) = D₀ (cX x) :=
  LinearMap.congr_fun (iY_comp_cotangentLiftObstruction I iY hY hiY hexY cX D₀) x

/-- Uniqueness characterization of `cotangentLiftObstruction`: an $S$-linear map
$g : I / I^2 \to_S J$ equals `cotangentLiftObstruction` iff $i_Y \circ g = D_0 \circ c_X$. -/
theorem cotangentLiftObstruction_eq_iff (D₀ : Ω →ₗ[S] E')
    (hker : ∀ x, D₀ (cX x) ∈ LinearMap.ker hY) (g : I.Cotangent →ₗ[S] J) :
    cotangentLiftObstruction I iY hY hiY hexY cX D₀ hker = g ↔ iY.comp g = D₀.comp cX := by
  refine ⟨fun h ↦ h ▸ iY_comp_cotangentLiftObstruction I iY hY hiY hexY cX D₀, fun hg ↦ ?_⟩
  ext x; apply hiY; rw [iY_cotangentLiftObstruction_apply]; exact (LinearMap.congr_fun hg x).symm

/-- The linear obstruction map `cotangentLiftObstruction` for a fixed lift $D_0$ vanishes if and
only if $D_0 \circ c_X = 0$. -/
theorem cotangentLiftObstruction_eq_zero_iff_comp_eq_zero (D₀ : Ω →ₗ[S] E')
    (hker : ∀ x, D₀ (cX x) ∈ LinearMap.ker hY) :
    cotangentLiftObstruction I iY hY hiY hexY cX D₀ hker = 0 ↔ D₀.comp cX = 0 := by
  rw [cotangentLiftObstruction_eq_iff, LinearMap.comp_zero, eq_comm]

/-- Right torsor shift law: perturbing $D_0$ on the right by $i_Y \circ v$ for $v : \Omega \to_S J$
shifts `cotangentLiftObstruction` by $v \circ c_X$. -/
theorem cotangentLiftObstruction_shift_right (D₀ : Ω →ₗ[S] E')
    (hker : ∀ x, D₀ (cX x) ∈ LinearMap.ker hY) (v : Ω →ₗ[S] J)
    (hker' : ∀ x, (D₀ + iY.comp v) (cX x) ∈ LinearMap.ker hY := fun x ↦ by
      rw [LinearMap.mem_ker, LinearMap.add_apply, map_add, LinearMap.comp_apply,
        hexY.apply_apply_eq_zero, add_zero]
      exact hker x) :
    cotangentLiftObstruction I iY hY hiY hexY cX (D₀ + iY.comp v) hker' =
      cotangentLiftObstruction I iY hY hiY hexY cX D₀ hker + v.comp cX := by
  ext x; apply hiY; simp

/-- Left torsor shift law: perturbing $D_0$ on the left as $i_Y \circ v + D_0$ shifts
`cotangentLiftObstruction` on the left by $v \circ c_X$. -/
theorem cotangentLiftObstruction_shift_left (D₀ : Ω →ₗ[S] E')
    (hker : ∀ x, D₀ (cX x) ∈ LinearMap.ker hY) (v : Ω →ₗ[S] J)
    (hker' : ∀ x, (iY.comp v + D₀) (cX x) ∈ LinearMap.ker hY := fun x ↦ by
      rw [LinearMap.mem_ker, LinearMap.add_apply, map_add, LinearMap.comp_apply,
        hexY.apply_apply_eq_zero, zero_add]
      exact hker x) :
    cotangentLiftObstruction I iY hY hiY hexY cX (iY.comp v + D₀) hker' =
      v.comp cX + cotangentLiftObstruction I iY hY hiY hexY cX D₀ hker := by
  ext x; apply hiY; simp

/-- Illusie's canonical cotangent obstruction class in the cokernel
$\mathrm{Hom}_S(I / I^2, J) \mathbin{/} \mathrm{im}(c_X^* : \mathrm{Hom}_S(\Omega, J) \to
\mathrm{Hom}_S(I / I^2, J))$, independent of the chosen lift $D_0$ of $df$. -/
noncomputable def cotangentLiftObstructionClass (D₀ : Ω →ₗ[S] E')
    (hker : ∀ x, D₀ (cX x) ∈ LinearMap.ker hY) :
    (I.Cotangent →ₗ[S] J) ⧸ LinearMap.range (LinearMap.lcomp S J cX) :=
  Submodule.Quotient.mk (cotangentLiftObstruction I iY hY hiY hexY cX D₀ hker)

/-- Explicit formula for `cotangentLiftObstructionClass`. -/
theorem cotangentLiftObstructionClass_def (D₀ : Ω →ₗ[S] E')
    (hker : ∀ x, D₀ (cX x) ∈ LinearMap.ker hY) :
    cotangentLiftObstructionClass I iY hY hiY hexY cX D₀ hker =
      Submodule.Quotient.mk (cotangentLiftObstruction I iY hY hiY hexY cX D₀ hker) :=
  rfl

/-- Invariance of `cotangentLiftObstructionClass` under changing the lift $D_0$ of $df$. -/
theorem cotangentLiftObstructionClass_congr {df : Ω →ₗ[S] Ω'}
    {D₀ D₁ : Ω →ₗ[S] E'} (hD₀ : hY.comp D₀ = df) (hD₁ : hY.comp D₁ = df)
    (hker₀ : ∀ x, D₀ (cX x) ∈ LinearMap.ker hY)
    (hker₁ : ∀ x, D₁ (cX x) ∈ LinearMap.ker hY) :
    cotangentLiftObstructionClass I iY hY hiY hexY cX D₀ hker₀ =
      cotangentLiftObstructionClass I iY hY hiY hexY cX D₁ hker₁ := by
  rw [cotangentLiftObstructionClass_def, cotangentLiftObstructionClass_def, Submodule.Quotient.eq,
    LinearMap.mem_range]
  have hmem : ∀ w, (D₀ - D₁) w ∈ LinearMap.range iY := fun w ↦ by
    rw [← hexY.linearMap_ker_eq, LinearMap.mem_ker, LinearMap.sub_apply, map_sub,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply, hD₀, hD₁, sub_self]
  let v : Ω →ₗ[S] J := (LinearEquiv.ofInjective iY hiY).symm.toLinearMap.comp
    ((D₀ - D₁).codRestrict (LinearMap.range iY) hmem)
  refine ⟨v, LinearMap.ext fun x ↦ hiY ?_⟩
  have hv : iY (v (cX x)) = D₀ (cX x) - D₁ (cX x) :=
    congrArg Subtype.val ((LinearEquiv.ofInjective iY hiY).apply_symm_apply
      ⟨(D₀ - D₁) (cX x), hmem (cX x)⟩)
  simp [LinearMap.lcomp_apply, hv]

/-- **Illusie's cotangent lifting criterion**: given $h_Y \circ D_0 = df$, the obstruction class
`cotangentLiftObstructionClass` vanishes if and only if there exists an $S$-linear lift
$D : \Omega \to_S E'$ satisfying $h_Y \circ D = df$ and $D \circ c_X = 0$. -/
theorem cotangentLiftObstructionClass_eq_zero_iff (df : Ω →ₗ[S] Ω')
    (D₀ : Ω →ₗ[S] E') (hD₀ : hY.comp D₀ = df) (hker : ∀ x, D₀ (cX x) ∈ LinearMap.ker hY) :
    cotangentLiftObstructionClass I iY hY hiY hexY cX D₀ hker = 0 ↔
      ∃ D : Ω →ₗ[S] E', hY.comp D = df ∧ D.comp cX = 0 := by
  rw [cotangentLiftObstructionClass_def, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨D₀ - iY.comp v, ?_, ?_⟩, fun ⟨D, hD, hDcX⟩ ↦ ?_⟩
  · ext w; simp [LinearMap.comp_apply, hexY.apply_apply_eq_zero, ← hD₀]
  · ext x
    have hvx : iY (v (cX x)) = D₀ (cX x) := by
      simpa [LinearMap.lcomp_apply] using congrArg iY (LinearMap.congr_fun hv x)
    simp [LinearMap.comp_apply, hvx]
  · have hmem : ∀ w, (D₀ - D) w ∈ LinearMap.range iY := fun w ↦ by
      rw [← hexY.linearMap_ker_eq, LinearMap.mem_ker, LinearMap.sub_apply, map_sub,
        ← LinearMap.comp_apply, ← LinearMap.comp_apply, hD₀, hD, sub_self]
    let v : Ω →ₗ[S] J := (LinearEquiv.ofInjective iY hiY).symm.toLinearMap.comp
      ((D₀ - D).codRestrict (LinearMap.range iY) hmem)
    refine ⟨v, LinearMap.ext fun x ↦ hiY ?_⟩
    have hv : iY (v (cX x)) = D₀ (cX x) - D (cX x) :=
      congrArg Subtype.val ((LinearEquiv.ofInjective iY hiY).apply_symm_apply
        ⟨(D₀ - D) (cX x), hmem (cX x)⟩)
    have h0 : D (cX x) = 0 := LinearMap.congr_fun hDcX x
    simp [LinearMap.lcomp_apply, hv, h0]

end ObstructionMap

section SectionObstruction

variable {S J E E' Ω Ω' : Type*} [CommRing S] [AddCommGroup J] [Module S J]
  [AddCommGroup E] [Module S E] [AddCommGroup E'] [Module S E']
  [AddCommGroup Ω] [Module S Ω] [AddCommGroup Ω'] [Module S Ω']

/-- Source-lift independence when $df = 0$: given two $S$-module sequences
$J \xrightarrow{i_X} E \xrightarrow{h_X} \Omega$ (exact with $i_X$ injective) and
$E' \xrightarrow{h_Y} \Omega'$ intertwined by $\widetilde{df} : E' \to_S E$ over
$df : \Omega' \to_S \Omega$, if $df = 0$, then the factored section obstruction
$i_X^{-1} \circ (s_X \circ df - \widetilde{df} \circ s_Y)$ is independent of $s_X : \Omega \to_S E$.
-/
theorem cotangentSectionObstruction_eq_of_df_eq_zero
    (iX : J →ₗ[S] E) (hX : E →ₗ[S] Ω) (hY : E' →ₗ[S] Ω')
    (hiX : Function.Injective iX) (hexX : Function.Exact iX hX)
    (df : Ω' →ₗ[S] Ω) (dfTilde : E' →ₗ[S] E)
    (hcomm : hX.comp dfTilde = df.comp hY) (hdf : df = 0)
    (sX₁ sX₂ : Ω →ₗ[S] E) (sY : Ω' →ₗ[S] E') :
    have hmem : ∀ (sX : Ω →ₗ[S] E) (w : Ω'),
        (sX.comp df - dfTilde.comp sY) w ∈ LinearMap.range iX := fun sX w ↦ by
      rw [← hexX.linearMap_ker_eq, LinearMap.mem_ker, LinearMap.sub_apply, hdf,
        LinearMap.comp_zero, LinearMap.zero_apply, zero_sub, map_neg, LinearMap.comp_apply,
        ← LinearMap.comp_apply hX dfTilde, hcomm, hdf, LinearMap.zero_comp, LinearMap.zero_apply,
        neg_zero]
    (LinearEquiv.ofInjective iX hiX).symm.toLinearMap.comp
      ((sX₁.comp df - dfTilde.comp sY).codRestrict (LinearMap.range iX) (hmem sX₁)) =
    (LinearEquiv.ofInjective iX hiX).symm.toLinearMap.comp
      ((sX₂.comp df - dfTilde.comp sY).codRestrict (LinearMap.range iX) (hmem sX₂)) := by
  intro hmem; ext w; apply hiX; simp [hdf]

end SectionObstruction

section ArithmeticObstructionWitnesses

/-- The prime ideal $(2) \subseteq \mathbb{Z}$, used for non-degenerate obstructed and unobstructed
witnesses of `cotangentLiftObstructionClass` along
$0 \to (2) / (4) \to \mathbb{Z} / (4) \to \mathbb{Z} / (2) \to 0$. -/
def evenIdeal : Ideal ℤ := Ideal.span {(2 : ℤ)}

/-- Explicit definition of `evenIdeal`. -/
theorem evenIdeal_def : evenIdeal = Ideal.span {(2 : ℤ)} := rfl

private lemma two_mem_evenIdeal : (2 : ℤ) ∈ evenIdeal := Ideal.subset_span rfl

private lemma dvd_four_of_mem_evenIdeal_sq {n : ℤ} (hn : n ∈ evenIdeal ^ 2) :
    (4 : ℤ) ∣ n := by
  rw [evenIdeal_def, pow_two, Ideal.mem_span_singleton_mul] at hn
  obtain ⟨z, hz, rfl⟩ := hn
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
  exact ⟨w, by ring⟩

/-- Exactness of the canonical arithmetic square-zero sequence
$0 \to (2) / (4) \to \mathbb{Z} / (4) \to \mathbb{Z} / (2) \to 0$. -/
theorem exact_cotangentToQuotientSquare_evenIdeal :
    Function.Exact evenIdeal.cotangentToQuotientSquare
      (Submodule.factor (Ideal.pow_le_self two_ne_zero : evenIdeal ^ 2 ≤ evenIdeal)) := by
  intro y
  obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective (evenIdeal ^ 2) y
  rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨fun hr ↦ ⟨evenIdeal.toCotangent ⟨r, hr⟩,
    evenIdeal.toCotangent_to_quotient_square ⟨r, hr⟩⟩, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := evenIdeal.toCotangent_surjective x
  rw [evenIdeal.toCotangent_to_quotient_square, Submodule.mkQ_apply,
    Submodule.mkQ_apply, Submodule.Quotient.eq] at hx
  simpa only [sub_sub_cancel] using evenIdeal.sub_mem a.2 (Ideal.pow_le_self two_ne_zero hx)

/-- Obstructed (negative) witness for `cotangentLiftObstructionClass`: for $I = (2) \subseteq
\mathbb{Z}$, the identity map on $\mathbb{Z} / I^2$ has non-zero Illusie obstruction class because
$\mathbb{Z} / 4\mathbb{Z} \twoheadrightarrow \mathbb{Z} / 2\mathbb{Z}$ admits no $\mathbb{Z}$-linear
section. -/
theorem cotangentLiftObstructionClass_evenIdeal_id_ne_zero :
    cotangentLiftObstructionClass evenIdeal evenIdeal.cotangentToQuotientSquare
      (Submodule.factor (Ideal.pow_le_self two_ne_zero : evenIdeal ^ 2 ≤ evenIdeal))
      evenIdeal.cotangentToQuotientSquare_injective exact_cotangentToQuotientSquare_evenIdeal
      evenIdeal.cotangentToQuotientSquare LinearMap.id
      (fun x ↦ LinearMap.mem_ker.mpr
        (exact_cotangentToQuotientSquare_evenIdeal.apply_apply_eq_zero x)) ≠ 0 := by
  intro h0
  rw [cotangentLiftObstructionClass_eq_zero_iff evenIdeal evenIdeal.cotangentToQuotientSquare
    (Submodule.factor (Ideal.pow_le_self two_ne_zero : evenIdeal ^ 2 ≤ evenIdeal))
    evenIdeal.cotangentToQuotientSquare_injective exact_cotangentToQuotientSquare_evenIdeal
    evenIdeal.cotangentToQuotientSquare
    (Submodule.factor (Ideal.pow_le_self two_ne_zero : evenIdeal ^ 2 ≤ evenIdeal))
    LinearMap.id (LinearMap.comp_id _)] at h0
  obtain ⟨D, hD, hDcX⟩ := h0
  obtain ⟨k, hk⟩ := Submodule.mkQ_surjective (evenIdeal ^ 2) (D ((evenIdeal ^ 2).mkQ 1))
  have h1 := LinearMap.congr_fun hD ((evenIdeal ^ 2).mkQ 1)
  rw [LinearMap.comp_apply, ← hk, Submodule.factor_mk, Submodule.factor_mk, Submodule.mkQ_apply,
    Submodule.mkQ_apply, Submodule.Quotient.eq, evenIdeal_def] at h1
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.mp h1
  have h2 : D (evenIdeal.cotangentToQuotientSquare
      (evenIdeal.toCotangent ⟨2, two_mem_evenIdeal⟩)) = 0 :=
    LinearMap.congr_fun hDcX (evenIdeal.toCotangent ⟨2, two_mem_evenIdeal⟩)
  rw [evenIdeal.toCotangent_to_quotient_square, Subtype.coe_mk,
    show (2 : ℤ) = 1 + 1 from rfl, map_add, map_add, ← hk, ← map_add, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at h2
  obtain ⟨q, hq⟩ := dvd_four_of_mem_evenIdeal_sq h2
  omega

/-- Nontriviality of the Illusie obstruction cokernel for $I = (2) \subseteq \mathbb{Z}$. -/
theorem nontrivial_cotangentLiftObstructionQuotient_evenIdeal :
    Nontrivial ((evenIdeal.Cotangent →ₗ[ℤ] evenIdeal.Cotangent) ⧸
      LinearMap.range (LinearMap.lcomp ℤ evenIdeal.Cotangent
        evenIdeal.cotangentToQuotientSquare)) :=
  nontrivial_of_ne _ _ cotangentLiftObstructionClass_evenIdeal_id_ne_zero

/-- Unobstructed (positive) witness on the nontrivial obstruction cokernel of $I = (2) \subseteq
\mathbb{Z}$: there exists a non-zero $\mathbb{Z}$-linear map $D_0 : \mathbb{Z} / I^2 \to
\mathbb{Z} / I^2$ whose Illusie obstruction class in the nontrivial quotient vanishes. -/
theorem exists_ne_zero_cotangentLiftObstructionClass_evenIdeal_eq_zero :
    ∃ (D₀ : (ℤ ⧸ evenIdeal ^ 2) →ₗ[ℤ] (ℤ ⧸ evenIdeal ^ 2))
      (hker : ∀ x, D₀ (evenIdeal.cotangentToQuotientSquare x) ∈
        LinearMap.ker (Submodule.factor
          (Ideal.pow_le_self two_ne_zero : evenIdeal ^ 2 ≤ evenIdeal))),
      D₀ ≠ 0 ∧
      cotangentLiftObstructionClass evenIdeal evenIdeal.cotangentToQuotientSquare
        (Submodule.factor (Ideal.pow_le_self two_ne_zero : evenIdeal ^ 2 ≤ evenIdeal))
        evenIdeal.cotangentToQuotientSquare_injective exact_cotangentToQuotientSquare_evenIdeal
        evenIdeal.cotangentToQuotientSquare D₀ hker = 0 := by
  let x₂ : evenIdeal.Cotangent := evenIdeal.toCotangent ⟨2, two_mem_evenIdeal⟩
  let v : (ℤ ⧸ evenIdeal ^ 2) →ₗ[ℤ] evenIdeal.Cotangent :=
    (evenIdeal ^ 2).liftQ (LinearMap.toSpanSingleton ℤ evenIdeal.Cotangent x₂) fun r hr ↦ by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact Ideal.Cotangent.smul_eq_zero_of_mem (Ideal.pow_le_self two_ne_zero hr) x₂
  let D₀ : (ℤ ⧸ evenIdeal ^ 2) →ₗ[ℤ] (ℤ ⧸ evenIdeal ^ 2) :=
    evenIdeal.cotangentToQuotientSquare.comp v
  have hker : ∀ x, D₀ (evenIdeal.cotangentToQuotientSquare x) ∈
      LinearMap.ker (Submodule.factor
        (Ideal.pow_le_self two_ne_zero : evenIdeal ^ 2 ≤ evenIdeal)) := fun x ↦
    LinearMap.mem_ker.mpr (exact_cotangentToQuotientSquare_evenIdeal.apply_apply_eq_zero (v _))
  refine ⟨D₀, hker, fun hD₀ ↦ ?_, ?_⟩
  · have h1 : D₀ ((evenIdeal ^ 2).mkQ 1) = 0 := by rw [hD₀, LinearMap.zero_apply]
    change evenIdeal.cotangentToQuotientSquare ((1 : ℤ) • x₂) = 0 at h1
    rw [one_smul, evenIdeal.toCotangent_to_quotient_square, Subtype.coe_mk, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨q, hq⟩ := dvd_four_of_mem_evenIdeal_sq h1
    omega
  · rw [cotangentLiftObstructionClass_eq_zero_iff evenIdeal evenIdeal.cotangentToQuotientSquare
      (Submodule.factor (Ideal.pow_le_self two_ne_zero : evenIdeal ^ 2 ≤ evenIdeal))
      evenIdeal.cotangentToQuotientSquare_injective exact_cotangentToQuotientSquare_evenIdeal
      evenIdeal.cotangentToQuotientSquare 0 D₀
      (LinearMap.ext fun w ↦ exact_cotangentToQuotientSquare_evenIdeal.apply_apply_eq_zero (v w))]
    exact ⟨0, LinearMap.comp_zero _, LinearMap.zero_comp _⟩

end ArithmeticObstructionWitnesses

end Algebra

section BaseChangeAdjunction

variable {R R' L L' M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R']
  [AddCommMonoid L] [Module R L]
  [AddCommMonoid L'] [Module R L'] [Module R' L'] [IsScalarTower R R' L']
  [AddCommMonoid M'] [Module R M'] [Module R' M'] [IsScalarTower R R' M'] {j : L →ₗ[R] L'}

/-- Universal Hom-tensor base-change adjunction: if $j : L \to_R L'$ satisfies `IsBaseChange R' j`
for a commutative semiring algebra $R \to R'$ and $M'$ is an $R'$-module with compatible $R$-action,
then lifting along $j$ defines an $R'$-linear equivalence
$\mathrm{Hom}_R(L, M') \simeq_{R'} \mathrm{Hom}_{R'}(L', M')$. -/
@[simps]
noncomputable def IsBaseChange.liftLinearEquiv (hj : IsBaseChange R' j) :
    (L →ₗ[R] M') ≃ₗ[R'] (L' →ₗ[R'] M') where
  toFun α := hj.lift α
  invFun β := (β.restrictScalars R).comp j
  left_inv α := hj.lift_comp α
  right_inv β := hj.algHom_ext _ _ fun x ↦ hj.lift_eq ((β.restrictScalars R).comp j) x
  map_add' α₁ α₂ := hj.algHom_ext _ _ fun x ↦ by
    rw [hj.lift_eq, LinearMap.add_apply, LinearMap.add_apply, hj.lift_eq, hj.lift_eq]
  map_smul' r' α := hj.algHom_ext _ _ fun x ↦ by
    rw [hj.lift_eq, RingHom.id_apply, LinearMap.smul_apply, LinearMap.smul_apply, hj.lift_eq]

/-- Explicit formula for `IsBaseChange.liftLinearEquiv`. -/
theorem IsBaseChange.liftLinearEquiv_def (hj : IsBaseChange R' j) (α : L →ₗ[R] M') :
    hj.liftLinearEquiv α = hj.lift α := rfl

/-- Lifting along a base-change map vanishes if and only if the original linear map vanishes. -/
theorem IsBaseChange.lift_eq_zero_iff (hj : IsBaseChange R' j) (α : L →ₗ[R] M') :
    hj.lift α = 0 ↔ α = 0 :=
  hj.liftLinearEquiv.map_eq_zero_iff

/-- Applying `IsBaseChange.liftLinearEquiv` yields `0` if and only if the input map is `0`. -/
@[grind =]
theorem IsBaseChange.liftLinearEquiv_eq_zero_iff (hj : IsBaseChange R' j) (α : L →ₗ[R] M') :
    hj.liftLinearEquiv α = 0 ↔ α = 0 :=
  hj.liftLinearEquiv.map_eq_zero_iff

end BaseChangeAdjunction

end CotangentLiftingObstructions

section CharPFrobeniusAndWittTwo

/-- Every $R$-derivation $d : S \to M$ on a characteristic-$p$ commutative semiring $S$ vanishes on
$p$-th powers: $d(s^p) = 0$. -/
theorem Derivation.apply_pow_charP {R S M : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [Module S M]
    (p : ℕ) [CharP S p] (d : Derivation R S M) (s : S) :
    d (s ^ p) = 0 := by
  rw [d.leibniz_pow, ← Nat.cast_smul_eq_nsmul S p, CharP.cast_eq_zero, zero_smul]

/-- For any commutative $R$-algebra $S$ of characteristic $p$, the universal Kähler differential
$\mathrm{d}_{S/R}(s^p) \in \Omega_{S/R}$ vanishes for every $s \in S$. -/
theorem KaehlerDifferential.D_pow_charP (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (p : ℕ) [CharP S p] (s : S) :
    KaehlerDifferential.D R S (s ^ p) = 0 :=
  (KaehlerDifferential.D R S).apply_pow_charP p s

/-- Given a commutative square of commutative rings $R \to S$ and $A \to B$ in which $B$ has
characteristic $p$ and every element in the image of $A \to B$ is a $p$-th power in $B$, the
induced $A$-linear map $\Omega_{A/R} \to \Omega_{B/S}$ on Kähler differentials vanishes. -/
theorem KaehlerDifferential.map_eq_zero_of_forall_exists_pow_charP
    (R S A B : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra A B] [Algebra S B] [Algebra R B]
    [IsScalarTower R A B] [IsScalarTower R S B]
    (p : ℕ) [CharP B p] (hpow : ∀ a : A, ∃ b : B, algebraMap A B a = b ^ p) :
    KaehlerDifferential.map R S A B = 0 := by
  apply LinearMap.ext; intro ω
  rw [LinearMap.zero_apply]
  have hmem : ω ∈ (⊤ : Submodule A Ω[A⁄R]) := Submodule.mem_top
  rw [← KaehlerDifferential.span_range_derivation R A] at hmem
  refine Submodule.span_induction ?_ (map_zero _)
    (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun a x _ hx ↦ by rw [map_smul, hx, smul_zero]) hmem
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := hpow a
  rw [KaehlerDifferential.map_D, hb, KaehlerDifferential.D_pow_charP S B p b]

/-- Frobenius-twisted commutative ring $F_* S$ on a carrier $S$: its underlying ring structure
coincides with $S$, while in characteristic $p$ (`[Fact p.Prime] [CharP S p]`) the `Algebra S`
structure acts through the $p$-th power Frobenius endomorphism $s \mapsto s^p$. -/
@[ext]
structure TruncatedWittVector.FrobeniusTwist (p : ℕ) (S : Type*) where
  /-- The underlying element of $S$. -/
  val : S

namespace TruncatedWittVector.FrobeniusTwist

section Ops
variable (p : ℕ) (S : Type*)
/-- Zero element of $F_* S$. -/
instance instZero [Zero S] : Zero (FrobeniusTwist p S) := ⟨⟨0⟩⟩

/-- Multiplicative identity of $F_* S$. -/
instance instOne [One S] : One (FrobeniusTwist p S) := ⟨⟨1⟩⟩

/-- Addition on $F_* S$. -/
instance instAdd [Add S] : Add (FrobeniusTwist p S) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Multiplication on $F_* S$. -/
instance instMul [Mul S] : Mul (FrobeniusTwist p S) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- Negation on $F_* S$. -/
instance instNeg [Neg S] : Neg (FrobeniusTwist p S) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on $F_* S$. -/
instance instSub [Sub S] : Sub (FrobeniusTwist p S) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Natural-number scalar multiplication on $F_* S$. -/
instance instSMulNat [SMul ℕ S] : SMul ℕ (FrobeniusTwist p S) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

/-- Integer scalar multiplication on $F_* S$. -/
instance instSMulInt [SMul ℤ S] : SMul ℤ (FrobeniusTwist p S) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

/-- Natural-number exponentiation on $F_* S$. -/
instance instPowNat [Pow S ℕ] : Pow (FrobeniusTwist p S) ℕ := ⟨fun x n ↦ ⟨x.val ^ n⟩⟩

/-- Natural-number coercion into $F_* S$. -/
instance instNatCast [NatCast S] : NatCast (FrobeniusTwist p S) := ⟨fun n ↦ ⟨n⟩⟩

/-- Integer coercion into $F_* S$. -/
instance instIntCast [IntCast S] : IntCast (FrobeniusTwist p S) := ⟨fun n ↦ ⟨n⟩⟩

variable {p S}
/-- Underlying value of `0 : FrobeniusTwist p S`. -/
@[simp, grind =] theorem zero_val [Zero S] : (0 : FrobeniusTwist p S).val = 0 := rfl

/-- Underlying value of `1 : FrobeniusTwist p S`. -/
@[simp, grind =] theorem one_val [One S] : (1 : FrobeniusTwist p S).val = 1 := rfl

/-- Underlying value of a sum in `FrobeniusTwist p S`. -/
@[simp, grind =] theorem add_val [Add S] (x y : FrobeniusTwist p S) :
    (x + y).val = x.val + y.val := rfl

/-- Underlying value of a product in `FrobeniusTwist p S`. -/
@[simp, grind =] theorem mul_val [Mul S] (x y : FrobeniusTwist p S) :
    (x * y).val = x.val * y.val := rfl

/-- Underlying value of a negation in `FrobeniusTwist p S`. -/
@[simp, grind =] theorem neg_val [Neg S] (x : FrobeniusTwist p S) : (-x).val = -x.val := rfl

/-- Underlying value of a difference in `FrobeniusTwist p S`. -/
@[simp, grind =] theorem sub_val [Sub S] (x y : FrobeniusTwist p S) :
    (x - y).val = x.val - y.val := rfl

/-- Underlying value of natural-number scalar multiplication in `FrobeniusTwist p S`. -/
@[simp, grind =] theorem nsmul_val [SMul ℕ S] (n : ℕ) (x : FrobeniusTwist p S) :
    (n • x).val = n • x.val := rfl

/-- Underlying value of integer scalar multiplication in `FrobeniusTwist p S`. -/
@[simp, grind =] theorem zsmul_val [SMul ℤ S] (n : ℤ) (x : FrobeniusTwist p S) :
    (n • x).val = n • x.val := rfl

/-- Underlying value of a natural-number power in `FrobeniusTwist p S`. -/
@[simp, grind =] theorem pow_val [Pow S ℕ] (x : FrobeniusTwist p S) (n : ℕ) :
    (x ^ n).val = x.val ^ n := rfl

/-- Underlying value of a natural-number cast into `FrobeniusTwist p S`. -/
@[simp, grind =] theorem natCast_val [NatCast S] (n : ℕ) : (n : FrobeniusTwist p S).val = n := rfl

/-- Underlying value of an integer cast into `FrobeniusTwist p S`. -/
@[simp, grind =] theorem intCast_val [IntCast S] (n : ℤ) : (n : FrobeniusTwist p S).val = n := rfl
end Ops

/-- Commutative ring structure on $F_* S$ inherited from $S$. -/
instance instCommRing (p : ℕ) (S : Type*) [CommRing S] : CommRing (FrobeniusTwist p S) :=
  Function.Injective.commRing val (fun _ _ ↦ FrobeniusTwist.ext)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Characteristic-$p$ instance on $F_* S$ inherited from $S$. -/
instance instCharP (p : ℕ) (S : Type*) [CommRing S] [CharP S p] : CharP (FrobeniusTwist p S) p where
  cast_eq_zero_iff n := by
    rw [FrobeniusTwist.ext_iff, natCast_val, zero_val]
    exact CharP.cast_eq_zero_iff S p n

/-- Nontriviality of $F_* S$ inherited from $S$. -/
instance instNontrivial (p : ℕ) (S : Type*) [Nontrivial S] : Nontrivial (FrobeniusTwist p S) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne S
  exact ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg val h)⟩⟩

/-- Canonical ring isomorphism $F_* S \simeq+* S$ forgetting the Frobenius scalar twist. -/
@[simps]
def equivRing (p : ℕ) (S : Type*) [CommRing S] : FrobeniusTwist p S ≃+* S :=
  { toFun := val, invFun := fun s ↦ ⟨s⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Underlying function of `equivRing`. -/
theorem equivRing_def (p : ℕ) (S : Type*) [CommRing S] : (equivRing p S).toFun = val := rfl

/-- Frobenius $S$-algebra structure on $F_* S$ in prime characteristic $p$, sending $s \in S$ to
$s^p \in F_* S$. -/
instance instAlgebra (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] [CharP S p] :
    Algebra S (FrobeniusTwist p S) :=
  RingHom.toAlgebra ((equivRing p S).symm.toRingHom.comp (frobenius S p))

/-- Evaluating the Frobenius algebra map `S → F_* S` sends `s` to `⟨s ^ p⟩`. -/
@[simp, grind =]
theorem algebraMap_apply (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] [CharP S p] (s : S) :
    algebraMap S (FrobeniusTwist p S) s = ⟨s ^ p⟩ := by
  ext; exact frobenius_def p s

/-- Underlying value of scalar multiplication `s • x` in `FrobeniusTwist p S`. -/
@[simp, grind =]
theorem smul_val (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] [CharP S p] (s : S)
    (x : FrobeniusTwist p S) : (s • x).val = s ^ p * x.val := by
  rw [Algebra.smul_def, mul_val, algebraMap_apply]

/-- Composite $R$-algebra structure on $F_* S$ induced by an $R$-algebra structure on $S$ via
$R \to S \xrightarrow{F} F_* S$ (kept as an explicit constructor to avoid diamonds with
`Algebra ℤ`). -/
@[instance_reducible]
def algebraOfAlgebra (R : Type*) [CommSemiring R] (p : ℕ) [Fact p.Prime] (S : Type*)
    [CommRing S] [CharP S p] [Algebra R S] : Algebra R (FrobeniusTwist p S) :=
  ((algebraMap S (FrobeniusTwist p S)).comp (algebraMap R S)).toAlgebra

/-- Scalar-tower witness accompanying `algebraOfAlgebra`. -/
theorem isScalarTower_algebraOfAlgebra (R : Type*) [CommSemiring R] (p : ℕ) [Fact p.Prime]
    (S : Type*) [CommRing S] [CharP S p] [Algebra R S] :
    @IsScalarTower R S (FrobeniusTwist p S)
      Algebra.toSMul Algebra.toSMul (algebraOfAlgebra R p S).toSMul :=
  @IsScalarTower.of_algebraMap_eq' R S (FrobeniusTwist p S) _ _ _
    _ _ (algebraOfAlgebra R p S) rfl

end TruncatedWittVector.FrobeniusTwist

/-- Let $R$ be a commutative ring and $S$ a commutative $R$-algebra of prime characteristic $p$.
For any compatible $R$-algebra structure on $F_* S$ (`IsScalarTower R S (FrobeniusTwist p S)`), the
$S$-linear map $\Omega_{S/R} \to \Omega_{F_* S / R}$ induced by $S \to F_* S$ vanishes identically.
-/
@[simp]
theorem KaehlerDifferential.map_frobenius_eq_zero {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p : ℕ) [Fact p.Prime] [CharP S p]
    [Algebra R (TruncatedWittVector.FrobeniusTwist p S)]
    [IsScalarTower R S (TruncatedWittVector.FrobeniusTwist p S)] :
    KaehlerDifferential.map R R S (TruncatedWittVector.FrobeniusTwist p S) = 0 := by
  apply KaehlerDifferential.map_eq_zero_of_forall_exists_pow_charP R R S
    (TruncatedWittVector.FrobeniusTwist p S) p
  intro s
  refine ⟨⟨s⟩, ?_⟩
  ext
  simp only [TruncatedWittVector.FrobeniusTwist.pow_val,
    TruncatedWittVector.FrobeniusTwist.algebraMap_apply]

/-- Base-changed Kähler differential pullback
$F_* S \otimes_S \Omega_{S/R} \to \Omega_{F_* S / R}$ along the characteristic-$p$ Frobenius
morphism $S \to F_* S$ vanishes identically. -/
@[simp]
theorem KaehlerDifferential.mapBaseChange_frobenius_eq_zero {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p : ℕ) [Fact p.Prime] [CharP S p]
    [Algebra R (TruncatedWittVector.FrobeniusTwist p S)]
    [IsScalarTower R S (TruncatedWittVector.FrobeniusTwist p S)] :
    KaehlerDifferential.mapBaseChange R S (TruncatedWittVector.FrobeniusTwist p S) = 0 := by
  apply LinearMap.ext; intro t
  refine TensorProduct.inductionOn t (fun x y ↦ ?_) fun x y hx hy ↦ ?_
  · rw [LinearMap.zero_apply, KaehlerDifferential.mapBaseChange_tmul,
      KaehlerDifferential.map_frobenius_eq_zero p, LinearMap.zero_apply, smul_zero]
  · rw [LinearMap.zero_apply, map_add]
    rw [LinearMap.zero_apply] at hx hy
    rw [hx, hy, add_zero]

namespace SquareZeroExtension

section AlgLiftFiber

/-- Preimage in $M$ of the lift difference $f(x) - f_0(x) \in \ker(\pi)$ along `E.ι`. -/
noncomputable def algLiftDiff {A B M P₀ : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module B M] (E : TauCeti.SquareZeroExtension A B M)
    [CommRing P₀] [Algebra A P₀] [Algebra P₀ B] [IsScalarTower A P₀ B]
    (f₀ f : { f : P₀ →ₐ[A] E.Ring // E.π.comp f = IsScalarTower.toAlgHom A P₀ B }) (x : P₀) : M :=
  ((E.exact (f.1 x - f₀.1 x)).mp (by
    rw [map_sub, sub_eq_zero]
    exact (AlgHom.congr_fun f.2 x).trans (AlgHom.congr_fun f₀.2 x).symm)).choose

/-- Explicit formula for `algLiftDiff`. -/
theorem algLiftDiff_def {A B M P₀ : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module B M] (E : TauCeti.SquareZeroExtension A B M)
    [CommRing P₀] [Algebra A P₀] [Algebra P₀ B] [IsScalarTower A P₀ B]
    (f₀ f : { f : P₀ →ₐ[A] E.Ring // E.π.comp f = IsScalarTower.toAlgHom A P₀ B }) (x : P₀) :
    algLiftDiff E f₀ f x = ((E.exact (f.1 x - f₀.1 x)).mp (by
      rw [map_sub, sub_eq_zero]
      exact (AlgHom.congr_fun f.2 x).trans (AlgHom.congr_fun f₀.2 x).symm)).choose := rfl

/-- Applying `E.ι` to `algLiftDiff E f₀ f x` recovers the difference `f.1 x - f₀.1 x`. -/
@[simp, grind =]
theorem ι_algLiftDiff {A B M P₀ : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module B M] (E : TauCeti.SquareZeroExtension A B M)
    [CommRing P₀] [Algebra A P₀] [Algebra P₀ B] [IsScalarTower A P₀ B]
    (f₀ f : { f : P₀ →ₐ[A] E.Ring // E.π.comp f = IsScalarTower.toAlgHom A P₀ B }) (x : P₀) :
    E.ι (algLiftDiff E f₀ f x) = f.1 x - f₀.1 x :=
  ((E.exact (f.1 x - f₀.1 x)).mp (by
    rw [map_sub, sub_eq_zero]
    exact (AlgHom.congr_fun f.2 x).trans (AlgHom.congr_fun f₀.2 x).symm)).choose_spec

variable {A B M P₀ : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
  (E : TauCeti.SquareZeroExtension A B M)
  [CommRing P₀] [Algebra A P₀] [Algebra P₀ B] [IsScalarTower A P₀ B]

/-- Linear map $P_0 \to_A M$ sending $x$ to the `E.ι`-preimage of $f(x) - f_0(x)$. -/
@[simps]
noncomputable def algLiftDiffLinearMap
    (f₀ f : { f : P₀ →ₐ[A] E.Ring // E.π.comp f = IsScalarTower.toAlgHom A P₀ B }) :
    P₀ →ₗ[A] M where
  toFun := algLiftDiff E f₀ f
  map_add' x y := E.ι_injective <| by
    rw [map_add, ι_algLiftDiff, ι_algLiftDiff, ι_algLiftDiff, map_add, map_add]; abel
  map_smul' a x := E.ι_injective <| by
    rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul B a (algLiftDiff E f₀ f x),
      E.ι_algebraMap_smul, ι_algLiftDiff, ι_algLiftDiff, Algebra.smul_def, Algebra.smul_def,
      map_mul, map_mul, f.1.commutes, f₀.1.commutes, ← mul_sub]

/-- Explicit evaluation formula for `algLiftDiffLinearMap`. -/
theorem algLiftDiffLinearMap_def
    (f₀ f : { f : P₀ →ₐ[A] E.Ring // E.π.comp f = IsScalarTower.toAlgHom A P₀ B }) (x : P₀) :
    algLiftDiffLinearMap E f₀ f x = algLiftDiff E f₀ f x := rfl

variable [Module P₀ M] [IsScalarTower P₀ B M]

/-- General derivation-torsor equivalence for any `TauCeti.SquareZeroExtension A B M`: given a
base $A$-algebra lift $f_0 : P_0 \to_A E.\mathrm{Ring}$ of $P_0 \to B$, translation by $f_0$
identifies $\mathrm{Der}_A(P_0, M)$ (`Derivation A P₀ M`) bijectively with the fiber of
$A$-algebra lifts of $P_0 \to B$ into $E.\mathrm{Ring}$. -/
noncomputable def algLiftFiberEquiv
    (f₀ : { f : P₀ →ₐ[A] E.Ring // E.π.comp f = IsScalarTower.toAlgHom A P₀ B }) :
    Derivation A P₀ M ≃ { f : P₀ →ₐ[A] E.Ring // E.π.comp f = IsScalarTower.toAlgHom A P₀ B } where
  toFun d :=
    ⟨{ toFun := fun x ↦ f₀.1 x + E.ι (d x)
       map_one' := by rw [map_one, d.map_one_eq_zero, map_zero, add_zero]
       map_mul' := fun x y ↦ by
         have hx : E.π (f₀.1 x) = algebraMap P₀ B x := AlgHom.congr_fun f₀.2 x
         have hy : E.π (f₀.1 y) = algebraMap P₀ B y := AlgHom.congr_fun f₀.2 y
         rw [map_mul, d.leibniz, map_add, add_mul, mul_add, mul_add, E.mul_ι, E.ι_mul,
           E.ι_mul_ι, add_zero, hx, hy, IsScalarTower.algebraMap_smul,
           IsScalarTower.algebraMap_smul]
         abel
       map_zero' := by rw [map_zero, map_zero, map_zero, add_zero]
       map_add' := fun x y ↦ by rw [map_add, map_add, map_add]; abel
       commutes' := fun a ↦ by rw [f₀.1.commutes, d.map_algebraMap, map_zero, add_zero] },
     AlgHom.ext fun x ↦ by
       simp only [AlgHom.comp_apply, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
         OneHom.coe_mk, map_add, E.π_ι, add_zero]
       exact AlgHom.congr_fun f₀.2 x⟩
  invFun f :=
    { toLinearMap := algLiftDiffLinearMap E f₀ f
      map_one_eq_zero' := E.ι_injective <| by
        change E.ι (algLiftDiff E f₀ f 1) = E.ι 0
        rw [ι_algLiftDiff, map_one, map_one, sub_self, map_zero]
      leibniz' := fun x y ↦ E.ι_injective <| by
        change E.ι (algLiftDiff E f₀ f (x * y)) =
          E.ι (x • algLiftDiff E f₀ f y + y • algLiftDiff E f₀ f x)
        have hprod : (f.1 x - f₀.1 x) * (f.1 y - f₀.1 y) = 0 := by
          rw [← ι_algLiftDiff E f₀ f x, ← ι_algLiftDiff E f₀ f y, E.ι_mul_ι]
        have hπx : E.π (f₀.1 x) = algebraMap P₀ B x := AlgHom.congr_fun f₀.2 x
        have hπy : E.π (f₀.1 y) = algebraMap P₀ B y := AlgHom.congr_fun f₀.2 y
        rw [map_add, ← IsScalarTower.algebraMap_smul B x (algLiftDiff E f₀ f y),
          ← IsScalarTower.algebraMap_smul B y (algLiftDiff E f₀ f x), ← hπx, ← hπy, ← E.mul_ι,
          ← E.mul_ι, ι_algLiftDiff, ι_algLiftDiff, ι_algLiftDiff, map_mul, map_mul]
        calc
          f.1 x * f.1 y - f₀.1 x * f₀.1 y
              = (f.1 x - f₀.1 x) * (f.1 y - f₀.1 y) +
                  (f₀.1 x * (f.1 y - f₀.1 y) + f₀.1 y * (f.1 x - f₀.1 x)) := by ring
          _ = f₀.1 x * (f.1 y - f₀.1 y) + f₀.1 y * (f.1 x - f₀.1 x) := by rw [hprod, zero_add] }
  left_inv d := by
    ext x; apply E.ι_injective
    exact (ι_algLiftDiff E f₀ _ x).trans (add_sub_cancel_left (f₀.1 x) (E.ι (d x)))
  right_inv f := by
    ext x
    exact congrArg (f₀.1 x + ·) (ι_algLiftDiff E f₀ f x) |>.trans (add_sub_cancel _ _)

/-- Evaluating `algLiftFiberEquiv E f₀ d` at `x` yields `f₀.1 x + E.ι (d x)`. -/
@[simp, grind =]
theorem algLiftFiberEquiv_apply
    (f₀ : { f : P₀ →ₐ[A] E.Ring // E.π.comp f = IsScalarTower.toAlgHom A P₀ B })
    (d : Derivation A P₀ M) (x : P₀) :
    (algLiftFiberEquiv E f₀ d).1 x = f₀.1 x + E.ι (d x) :=
  rfl

/-- Applying `E.ι` to `(algLiftFiberEquiv E f₀).symm f x` recovers `f.1 x - f₀.1 x`. -/
@[simp, grind =]
theorem ι_algLiftFiberEquiv_symm_apply
    (f₀ f : { f : P₀ →ₐ[A] E.Ring // E.π.comp f = IsScalarTower.toAlgHom A P₀ B }) (x : P₀) :
    E.ι ((algLiftFiberEquiv E f₀).symm f x) = f.1 x - f₀.1 x :=
  ι_algLiftDiff E f₀ f x

end AlgLiftFiber

end SquareZeroExtension

namespace TruncatedWittVector

/-- Zeroth Witt coordinate projection $R_W : W_2(S) \to+* S$ on length-two $p$-typical Witt
vectors. -/
noncomputable def coeffZeroHom (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] :
    TruncatedWittVector p 2 S →+* S :=
  RingHom.liftOfRightInverse (WittVector.truncate 2) TruncatedWittVector.out
    (fun x ↦ by
      simp only [WittVector.truncate, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      exact TruncatedWittVector.truncateFun_out x)
    ⟨WittVector.constantCoeff, fun x hx ↦ by
      rw [WittVector.mem_ker_truncate] at hx
      exact hx 0 Nat.zero_lt_two⟩

/-- Evaluating `coeffZeroHom p S` extracts the zeroth Witt coordinate `x.coeff 0`. -/
@[simp, grind =]
theorem coeffZeroHom_apply (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S]
    (x : TruncatedWittVector p 2 S) : coeffZeroHom p S x = x.coeff 0 := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p 2 S x
  rw [coeffZeroHom, RingHom.liftOfRightInverse_comp_apply, WittVector.constantCoeff_apply,
    WittVector.coeff_truncate]
  rfl

/-- Surjectivity of the zeroth Witt coordinate homomorphism $R_W : W_2(S) \to+* S$. -/
theorem coeffZeroHom_surjective (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] :
    Function.Surjective (coeffZeroHom p S) := fun s ↦
  ⟨WittVector.truncate 2 (WittVector.teichmuller p s), by
    rw [coeffZeroHom_apply, WittVector.coeff_truncate]
    exact WittVector.teichmuller_coeff_zero p s⟩

/-- Length-two Verschiebung additive homomorphism $V : S \to+ W_2(S)$ sending $s \in S$ to
$\mathrm{truncate}_2(V([s])) = (0, s) \in W_2(S)$. -/
noncomputable def verschiebungOne (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] :
    S →+ TruncatedWittVector p 2 S where
  toFun s := WittVector.truncate 2 (WittVector.verschiebung (WittVector.teichmuller p s))
  map_zero' := by rw [WittVector.teichmuller_zero, map_zero, map_zero]
  map_add' x y := by
    rw [← (WittVector.truncate (p := p) (R := S) 2).map_add, ← WittVector.verschiebung.map_add]
    ext ⟨i, hi⟩
    match i, hi with
    | 0, _ => simp only [WittVector.coeff_truncate, WittVector.verschiebung_coeff_zero]
    | 1, _ =>
      simp only [WittVector.coeff_truncate, WittVector.verschiebung_coeff_succ,
        WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]

/-- Explicit formula for `verschiebungOne`. -/
theorem verschiebungOne_def (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] (s : S) :
    verschiebungOne p S s =
      WittVector.truncate 2 (WittVector.verschiebung (WittVector.teichmuller p s)) :=
  rfl

/-- The zeroth Witt coordinate of `verschiebungOne p S s` is `0`. -/
@[simp, grind =]
theorem coeff_verschiebungOne_zero (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] (s : S) :
    (verschiebungOne p S s).coeff 0 = 0 := by
  simp only [verschiebungOne_def, WittVector.coeff_truncate, Fin.val_zero,
    WittVector.verschiebung_coeff_zero]

/-- The first Witt coordinate of `verschiebungOne p S s` is `s`. -/
@[simp, grind =]
theorem coeff_verschiebungOne_one (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] (s : S) :
    (verschiebungOne p S s).coeff 1 = s := by
  simp only [verschiebungOne_def, WittVector.coeff_truncate, Fin.val_one,
    WittVector.verschiebung_coeff_succ, WittVector.teichmuller_coeff_zero]

/-- Injectivity of the length-two Verschiebung map $V : S \to+ W_2(S)$. -/
theorem verschiebungOne_injective (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] :
    Function.Injective (verschiebungOne p S) := fun x y hxy ↦ by
  have h1 := congrArg (TruncatedWittVector.coeff 1) hxy
  rwa [coeff_verschiebungOne_one, coeff_verschiebungOne_one] at h1

private lemma verschiebungOne_coeff_one_of_coeff_zero_eq_zero (p : ℕ) [Fact p.Prime] (S : Type*)
    [CommRing S] {x : TruncatedWittVector p 2 S} (hx : x.coeff 0 = 0) :
    verschiebungOne p S (x.coeff 1) = x := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p 2 S x
  rw [WittVector.coeff_truncate] at hx
  ext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact (coeff_verschiebungOne_zero p S _).trans hx.symm
  | 1, _ => exact coeff_verschiebungOne_one p S _

/-- Exactness of $0 \to S \xrightarrow{V} W_2(S) \xrightarrow{R_W} S \to 0$. -/
theorem exact_verschiebungOne_coeffZeroHom (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] :
    Function.Exact (verschiebungOne p S) (coeffZeroHom p S) := fun x ↦ by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [coeffZeroHom_apply] at hx
    exact ⟨x.coeff 1, verschiebungOne_coeff_one_of_coeff_zero_eq_zero p S hx⟩
  · rintro ⟨s, rfl⟩; rw [coeffZeroHom_apply, coeff_verschiebungOne_zero]

/-- In characteristic $p$, multiplying $y \in W_2(S)$ against $V(s)$ scales $s$ by the $p$-th
power of the zeroth coordinate of $y$: $y \cdot V(s) = V(y_0^p s)$. -/
theorem mul_verschiebungOne_charP (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] [CharP S p]
    (y : TruncatedWittVector p 2 S) (s : S) :
    y * verschiebungOne p S s = verschiebungOne p S (y.coeff 0 ^ p * s) := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p 2 S y
  rw [verschiebungOne_def, verschiebungOne_def, mul_comm,
    ← (WittVector.truncate (p := p) (R := S) 2).map_mul, ← WittVector.verschiebung_mul_frobenius]
  ext ⟨i, hi⟩
  match i, hi with
  | 0, _ => simp only [WittVector.coeff_truncate, WittVector.verschiebung_coeff_zero]
  | 1, _ =>
    simp only [WittVector.coeff_truncate, WittVector.verschiebung_coeff_succ,
      WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero,
      WittVector.coeff_frobenius_charP, mul_comm]
    rfl

/-- In characteristic $p$, the Verschiebung kernel $\ker(R_W : W_2(S) \to+* S)$ has square zero:
$(\ker R_W)^2 = \bot$. -/
theorem ker_coeffZeroHom_sq_eq_bot (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] [CharP S p] :
    RingHom.ker (coeffZeroHom p S) ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  rw [RingHom.mem_ker, coeffZeroHom_apply] at hx hy
  rw [← verschiebungOne_coeff_one_of_coeff_zero_eq_zero p S hy, mul_verschiebungOne_charP, hx,
    zero_pow (Fact.out : p.Prime).ne_zero, zero_mul, map_zero]

/-- Canonical square-zero $\mathbb{Z}$-algebra extension (`TauCeti.SquareZeroExtension`)
$0 \to F_* S \xrightarrow{V} W_2(S) \xrightarrow{R_W} S \to 0$ of a characteristic-$p$ commutative
ring $S$ by its Frobenius-twisted module $F_* S$. -/
noncomputable def wittTwoSquareZeroExtension (p : ℕ) [Fact p.Prime] (S : Type*)
    [CommRing S] [CharP S p] :
    TauCeti.SquareZeroExtension ℤ S (FrobeniusTwist p S) where
  Ring := TruncatedWittVector p 2 S
  π := (coeffZeroHom p S).toIntAlgHom
  π_surjective := coeffZeroHom_surjective p S
  ι := (verschiebungOne p S).comp (FrobeniusTwist.equivRing p S).toAddMonoidHom
  ι_injective _ _ hxy := FrobeniusTwist.ext (verschiebungOne_injective p S hxy)
  exact x := by
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hx0 : x.coeff 0 = 0 := (coeffZeroHom_apply p S x).symm.trans hx
      exact ⟨⟨x.coeff 1⟩, verschiebungOne_coeff_one_of_coeff_zero_eq_zero p S hx0⟩
    · rintro ⟨m, rfl⟩
      exact (coeffZeroHom_apply p S _).trans (coeff_verschiebungOne_zero p S m.val)
  mul_ι x m := by
    change x * verschiebungOne p S m.val = verschiebungOne p S ((coeffZeroHom p S x • m).val)
    rw [mul_verschiebungOne_charP, coeffZeroHom_apply, FrobeniusTwist.smul_val]

/-- The underlying ring of `wittTwoSquareZeroExtension p S` is `TruncatedWittVector p 2 S`. -/
theorem wittTwoSquareZeroExtension_def (p : ℕ) [Fact p.Prime] (S : Type*)
    [CommRing S] [CharP S p] :
    (wittTwoSquareZeroExtension p S).Ring = TruncatedWittVector p 2 S :=
  rfl

/-- Evaluating the projection of `wittTwoSquareZeroExtension p S` extracts `x.coeff 0`. -/
@[simp, grind =]
theorem wittTwoSquareZeroExtension_π_apply (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S]
    [CharP S p] (x : TruncatedWittVector p 2 S) :
    (wittTwoSquareZeroExtension p S).π x = x.coeff 0 :=
  coeffZeroHom_apply p S x

/-- Evaluating the kernel inclusion of `wittTwoSquareZeroExtension p S` yields `verschiebungOne`. -/
@[simp, grind =]
theorem wittTwoSquareZeroExtension_ι_apply (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S]
    [CharP S p] (m : FrobeniusTwist p S) :
    (wittTwoSquareZeroExtension p S).ι m = verschiebungOne p S m.val :=
  rfl

section WittAlgLift
variable (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] [CharP S p]
  {P₀ : Type*} [CommRing P₀] [Algebra P₀ S]
  [Module P₀ (FrobeniusTwist p S)] [IsScalarTower P₀ S (FrobeniusTwist p S)]

/-- Given a base $\mathbb{Z}$-algebra lift $f_0 : P_0 \to_{\mathbb{Z}} W_2(S)$ of $P_0 \to S$,
translation by $f_0$ identifies $\mathrm{Der}_{\mathbb{Z}}(P_0, F_* S)$ (`Derivation`) bijectively
with the fiber of $\mathbb{Z}$-algebra lifts of $P_0 \to S$ into $W_2(S)$. -/
noncomputable def wittAlgLiftFiberEquiv
    (f₀ : { f : P₀ →ₐ[ℤ] (wittTwoSquareZeroExtension p S).Ring //
      (wittTwoSquareZeroExtension p S).π.comp f = IsScalarTower.toAlgHom ℤ P₀ S }) :
    Derivation ℤ P₀ (FrobeniusTwist p S) ≃
      { f : P₀ →ₐ[ℤ] (wittTwoSquareZeroExtension p S).Ring //
        (wittTwoSquareZeroExtension p S).π.comp f = IsScalarTower.toAlgHom ℤ P₀ S } :=
  SquareZeroExtension.algLiftFiberEquiv (wittTwoSquareZeroExtension p S) f₀

/-- Explicit formula for `wittAlgLiftFiberEquiv`. -/
theorem wittAlgLiftFiberEquiv_def
    (f₀ : { f : P₀ →ₐ[ℤ] (wittTwoSquareZeroExtension p S).Ring //
      (wittTwoSquareZeroExtension p S).π.comp f = IsScalarTower.toAlgHom ℤ P₀ S }) :
    wittAlgLiftFiberEquiv p S f₀ =
      SquareZeroExtension.algLiftFiberEquiv (wittTwoSquareZeroExtension p S) f₀ := rfl

/-- Evaluating `wittAlgLiftFiberEquiv p S f₀ d` at `x` shifts `f₀.1 x` by `ι (d x)`. -/
@[simp, grind =]
theorem wittAlgLiftFiberEquiv_apply
    (f₀ : { f : P₀ →ₐ[ℤ] (wittTwoSquareZeroExtension p S).Ring //
      (wittTwoSquareZeroExtension p S).π.comp f = IsScalarTower.toAlgHom ℤ P₀ S })
    (d : Derivation ℤ P₀ (FrobeniusTwist p S)) (x : P₀) :
    (wittAlgLiftFiberEquiv p S f₀ d).1 x = f₀.1 x + (wittTwoSquareZeroExtension p S).ι (d x) := by
  rw [wittAlgLiftFiberEquiv_def, SquareZeroExtension.algLiftFiberEquiv_apply]

end WittAlgLift

/-- Non-splitting witness for `wittTwoSquareZeroExtension`: for every prime $p$, the extension
$0 \to F_* (\mathbb{Z}/p\mathbb{Z}) \to W_2(\mathbb{Z}/p\mathbb{Z}) \to \mathbb{Z}/p\mathbb{Z}
\to 0$ admits no ring homomorphism section. -/
theorem isEmpty_splitting_wittTwo_zmod (p : ℕ) [Fact p.Prime] :
    IsEmpty (wittTwoSquareZeroExtension p (ZMod p)).Splitting := by
  refine ⟨fun s ↦ ?_⟩
  have h1 : s.toAlgHom.toRingHom (p : ZMod p) = (p : TruncatedWittVector p 2 (ZMod p)) :=
    map_natCast s.toAlgHom.toRingHom p
  rw [CharP.cast_eq_zero, map_zero] at h1
  have h2 : (0 : TruncatedWittVector p 2 (ZMod p)).coeff 1 =
      (p : TruncatedWittVector p 2 (ZMod p)).coeff 1 :=
    congrArg (TruncatedWittVector.coeff 1) h1
  rw [TruncatedWittVector.coeff_zero] at h2
  have hp1 : (p : TruncatedWittVector p 2 (ZMod p)).coeff 1 = 1 := by
    rw [← map_natCast (WittVector.truncate (p := p) (R := ZMod p) 2) p, WittVector.coeff_truncate]
    exact WittVector.coeff_p_one p (ZMod p)
  exact zero_ne_one (h2.trans hp1)

/-- Nontrivial lift-fiber witness for `wittTwoSquareZeroExtension`: over any characteristic-$p$
commutative ring $S$ and any $\mathbb{Z}[X]$-algebra structure on $S$, the fiber of
$\mathbb{Z}$-algebra lifts of $\mathbb{Z}[X] \to S$ into $W_2(S)$ is `Nontrivial`. -/
theorem nontrivial_wittAlgLiftFiber_polynomial (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S]
    [CharP S p] [Algebra (Polynomial ℤ) S] :
    Nontrivial { f : Polynomial ℤ →ₐ[ℤ] (wittTwoSquareZeroExtension p S).Ring //
      (wittTwoSquareZeroExtension p S).π.comp f = IsScalarTower.toAlgHom ℤ (Polynomial ℤ) S } := by
  let s₀ : S := algebraMap (Polynomial ℤ) S Polynomial.X
  let y₀ : (wittTwoSquareZeroExtension p S).Ring :=
    WittVector.truncate 2 (WittVector.teichmuller p s₀)
  have hy₀ : (wittTwoSquareZeroExtension p S).π y₀ = s₀ := by
    rw [wittTwoSquareZeroExtension_π_apply, WittVector.coeff_truncate]
    exact WittVector.teichmuller_coeff_zero p s₀
  let f₀ : { f : Polynomial ℤ →ₐ[ℤ] (wittTwoSquareZeroExtension p S).Ring //
      (wittTwoSquareZeroExtension p S).π.comp f = IsScalarTower.toAlgHom ℤ (Polynomial ℤ) S } :=
    ⟨Polynomial.aeval y₀, by
      apply Polynomial.algHom_ext
      rw [AlgHom.comp_apply, Polynomial.aeval_X, hy₀, IsScalarTower.toAlgHom_apply]⟩
  let v₁ : (wittTwoSquareZeroExtension p S).Ring := (wittTwoSquareZeroExtension p S).ι 1
  let f₁ : { f : Polynomial ℤ →ₐ[ℤ] (wittTwoSquareZeroExtension p S).Ring //
      (wittTwoSquareZeroExtension p S).π.comp f = IsScalarTower.toAlgHom ℤ (Polynomial ℤ) S } :=
    ⟨Polynomial.aeval (y₀ + v₁), by
      apply Polynomial.algHom_ext
      rw [AlgHom.comp_apply, Polynomial.aeval_X, map_add, hy₀,
        (wittTwoSquareZeroExtension p S).π_ι, add_zero, IsScalarTower.toAlgHom_apply]⟩
  refine ⟨⟨f₀, f₁, fun h ↦ ?_⟩⟩
  have hX : f₀.1 Polynomial.X = f₁.1 Polynomial.X :=
    AlgHom.congr_fun (congrArg Subtype.val h) Polynomial.X
  simp only [f₀, f₁, Polynomial.aeval_X, left_eq_add] at hX
  have hv0 : verschiebungOne p S 1 = 0 := hX
  have h1 := congrArg (TruncatedWittVector.coeff 1) hv0
  rw [coeff_verschiebungOne_one, TruncatedWittVector.coeff_zero] at h1
  have hp : p ∣ 1 := (CharP.cast_eq_zero_iff S p 1).mp (by rw [Nat.cast_one]; exact h1)
  exact (Fact.out : p.Prime).not_dvd_one hp

end TruncatedWittVector

end CharPFrobeniusAndWittTwo

end
