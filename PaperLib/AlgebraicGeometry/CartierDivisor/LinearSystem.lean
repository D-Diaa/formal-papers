module

public import PaperLib.AlgebraicGeometry.CartierDivisor.OrderSupport
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

/-!
# Global Sections, Complete Cartier Linear Systems, and Base-Point-Freeness

On an integral scheme $X$, every nonzero global section $s \in \Gamma(X, \mathcal{O}_X(D))
\setminus \{0\}$ of $\mathcal{O}_X(D)$ determines a rational unit $q_s \in K(X)^\times$
(`sectionRationalUnit`) and an effective Cartier divisor of zeros $\mathrm{div}_D(s) = D +
\mathrm{div}(q_s)$ (`divOfSection`). We prove:
1. **Zero-divisor duality with nonvanishing loci**: $U_{\mathrm{triv}}(\mathrm{div}_D(s)) = X_s$,
   $\mathrm{Supp}(\mathrm{div}_D(s)) = X \setminus X_s$, $\mathrm{div}_D(s) = 0 \iff X_s = X$,
   $\mathrm{div}_{D+E}(s \cdot t) = \mathrm{div}_D(s) + \mathrm{div}_E(t)$, and unique global-unit
   scaling for equal zero divisors.
2. **Complete linear system bijections**: $(\Gamma(X, \mathcal{O}_X(D)) \setminus \{0\}) /
   \Gamma(X, \mathcal{O}_X)^\times \simeq \lvert D \rvert$, specializing to
   $\mathbb{P}_k(\Gamma(X, \mathcal{O}_X(D))) \simeq \lvert D \rvert$ when $k \xrightarrow{\sim}
   \Gamma(X, \mathcal{O}_X)$.
3. **Base locus and global generation**: $x \notin \mathrm{Bs}\lvert D \rvert \iff \exists s \in
   \Gamma(X, \mathcal{O}_X(D)),\, x \in X_s$, so $\lvert D \rvert$ is base-point-free iff
   $\mathcal{O}_X(D)$ is globally generated; plus `[Nontrivial]` witnesses on
   $\mathrm{Spec}\,\mathbb{Z}$ and $\mathbb{P}^1_K$ ($\mathbb{P}^1_{\mathbb{Q}}$).

## Main declarations

- `Scheme.CartierDivisor.sectionRationalUnit`, `Scheme.CartierDivisor.divOfSection`,
  `Scheme.CartierDivisor.trivialOpen_divOfSection`, `Scheme.CartierDivisor.support_divOfSection`,
  `Scheme.CartierDivisor.divOfSection_eq_zero_iff`,
  `Scheme.CartierDivisor.divOfSection_sectionsMul`, `Scheme.CartierDivisor.divOfSection_eq_iff`,
  `Scheme.CartierDivisor.existsUnique_unit_smul_of_divOfSection_eq`.
- `Scheme.CartierDivisor.completeLinearSystem`, `Scheme.CartierDivisor.globalUnitOrbitSetoid`,
  `Scheme.CartierDivisor.sectionQuotientEquivCompleteLinearSystem`,
  `Scheme.CartierDivisor.nonempty_completeLinearSystem_iff`,
  `Scheme.CartierDivisor.projectivizationEquivCompleteLinearSystem`,
  `Scheme.CartierDivisor.projectivizationEquivCompleteLinearSystemOfOver`.
- `Scheme.CartierDivisor.baseLocus`, `Scheme.CartierDivisor.IsBasePointFree`,
  `Scheme.CartierDivisor.notMem_baseLocus_iff`,
  `Scheme.CartierDivisor.isBasePointFree_iff_isGloballyGenerated`,
  `Scheme.CartierDivisor.isBasePointFree_cartierDivTwoSpecInt`,
  `Scheme.CartierDivisor.negOneCartierDivProjectiveLine`,
  `Scheme.CartierDivisor.not_isBasePointFree_negOneCartierDivProjectiveLine`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X]

local instance : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, Opens.mem_top _⟩⟩

private lemma restrict_add_cartierDivisor (D E : CartierDivisor X) (U : X.Opens) :
    (D + E) |_ U = D |_ U + E |_ U := by
  simp [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict]

/-- For every Cartier divisor $D$ on an integral scheme $X$, $\mathcal{O}_X(D)$ is invertible. -/
instance instIsInvertibleSheaf (D : CartierDivisor X) : SheafOfModules.isInvertible X D.sheaf :=
  D.isInvertible_sheaf

/-! ### Part 1: Zero Divisor of a Nonzero Global Section -/

/-- The nonzero rational function $q_s \in K(X)^\times$ corresponding to a nonzero global section
$s \in \Gamma(X, \mathcal{O}_X(D)) \setminus \{0\}$ via $\mathcal{O}_X(D) \hookrightarrow
\mathcal{K}_X$ and $\Gamma(X, \mathcal{K}_X) \simeq K(X)$. -/
def sectionRationalUnit (D : CartierDivisor X) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    X.functionFieldˣ :=
  Units.mk0 (Scheme.rationalFunctionsEquiv ⊤ (Scheme.Modules.Hom.app D.sheafι ⊤ s)) fun h0 ↦
    hs <| D.sheafι_app_injective ⊤ <|
      ((Scheme.rationalFunctionsEquiv ⊤).injective (h0.trans (map_zero _).symm)).trans
        (map_zero (Scheme.Modules.Hom.app D.sheafι ⊤).hom).symm

/-- Definitional unfolding of `sectionRationalUnit`. -/
theorem sectionRationalUnit_def (D : CartierDivisor X) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    D.sectionRationalUnit hs =
      Units.mk0 (Scheme.rationalFunctionsEquiv ⊤ (Scheme.Modules.Hom.app D.sheafι ⊤ s)) (fun h0 ↦
        hs <| D.sheafι_app_injective ⊤ <|
          ((Scheme.rationalFunctionsEquiv ⊤).injective (h0.trans (map_zero _).symm)).trans
            (map_zero (Scheme.Modules.Hom.app D.sheafι ⊤).hom).symm) := by rfl

/-- Coercion of `D.sectionRationalUnit hs` to $K(X)$ equals the rational image of $s$. -/
@[simp, grind =]
lemma val_sectionRationalUnit (D : CartierDivisor X) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    ((D.sectionRationalUnit hs : X.functionFieldˣ) : X.functionField) =
      Scheme.rationalFunctionsEquiv ⊤ (Scheme.Modules.Hom.app D.sheafι ⊤ s) := Units.val_mk0 _

/-- Equal nonzero global sections of $\mathcal{O}_X(D)$ yield the same rational unit. -/
lemma sectionRationalUnit_congr (D : CartierDivisor X) {s₁ s₂ : Γ(D.sheaf, ⊤)}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (h : s₁ = s₂) :
    D.sectionRationalUnit hs₁ = D.sectionRationalUnit hs₂ := by subst h; rfl

/-- Two nonzero global sections of $\mathcal{O}_X(D)$ determine the same rational unit in
$K(X)^\times$ if and only if they are equal. -/
@[simp, grind =]
theorem sectionRationalUnit_eq_iff {D : CartierDivisor X} {s₁ s₂ : Γ(D.sheaf, ⊤)}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    D.sectionRationalUnit hs₁ = D.sectionRationalUnit hs₂ ↔ s₁ = s₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ D.sectionRationalUnit_congr hs₁ hs₂ h⟩
  have hval := congrArg Units.val h
  rw [val_sectionRationalUnit, val_sectionRationalUnit] at hval
  exact D.sheafι_app_injective ⊤ ((Scheme.rationalFunctionsEquiv ⊤).injective hval)

/-- On an integral scheme $X$, scalar multiplication $r \mapsto r \cdot s$ on any nonzero global
section $s \in \Gamma(X, \mathcal{O}_X(D)) \setminus \{0\}$ is injective. -/
theorem smul_left_injective_of_ne_zero {D : CartierDivisor X} {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    Function.Injective fun r : Γ(X, ⊤) ↦ r • s := fun r₁ r₂ hr ↦ by
  have hval := congrArg
    (fun t ↦ Scheme.rationalFunctionsEquiv ⊤ (Scheme.Modules.Hom.app D.sheafι ⊤ t)) hr
  dsimp only at hval
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, map_smul, map_smul,
    Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
    ← val_sectionRationalUnit D hs] at hval
  exact X.germToFunctionField_injective ⊤
    (mul_right_cancel₀ (D.sectionRationalUnit hs).ne_zero hval)

/-- Scaling a nonzero global section of $\mathcal{O}_X(D)$ by a global unit stays nonzero. -/
theorem unit_smul_ne_zero {D : CartierDivisor X} (u : Γ(X, ⊤)ˣ) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    (u : Γ(X, ⊤)) • s ≠ 0 := fun h0 ↦ hs <| by
  calc
    s = ((u⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) • ((u : Γ(X, ⊤)) • s) := by
      rw [smul_smul, Units.inv_mul, one_smul]
    _ = 0 := by rw [h0, smul_zero]

/-- Scaling $s$ by a global unit $u \in \Gamma(X, \mathcal{O}_X)^\times$ multiplies
`D.sectionRationalUnit hs` by the image of $u$ in $K(X)^\times$. -/
@[simp, grind =]
lemma sectionRationalUnit_unit_smul (D : CartierDivisor X) (u : Γ(X, ⊤)ˣ)
    {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    D.sectionRationalUnit (unit_smul_ne_zero u hs) =
      Scheme.regularUnitToFunctionField X ⊤ u * D.sectionRationalUnit hs := by
  ext; rw [val_sectionRationalUnit, Units.val_mul, Scheme.regularUnitToFunctionField_apply,
    Units.coe_map, Scheme.Modules.Hom.app_smul, map_smul, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra, val_sectionRationalUnit]; rfl

/-- **Nonvanishing of products of nonzero global sections:** for nonzero global sections
$s \in \Gamma(X, \mathcal{O}_X(D))$ and $t \in \Gamma(X, \mathcal{O}_X(E))$, their product
$s \cdot t \in \Gamma(X, \mathcal{O}_X(D + E))$ is nonzero. -/
theorem sectionsMul_top_ne_zero {D E : CartierDivisor X} {s : Γ(D.sheaf, ⊤)} {t : Γ(E.sheaf, ⊤)}
    (hs : s ≠ 0) (ht : t ≠ 0) :
    sectionsMul D E ⊤ s t ≠ 0 := fun h0 ↦ by
  have hval := congrArg
    (fun m ↦ Scheme.rationalFunctionsEquiv ⊤ (Scheme.Modules.Hom.app (D + E).sheafι ⊤ m)) h0
  rw [sheafι_app_sectionsMul, Scheme.rationalFunctionsEquiv_mulBilin,
    ← D.val_sectionRationalUnit hs, ← E.val_sectionRationalUnit ht,
    map_zero (Scheme.Modules.Hom.app (D + E).sheafι ⊤).hom, map_zero] at hval
  exact mul_ne_zero (D.sectionRationalUnit hs).ne_zero (E.sectionRationalUnit ht).ne_zero hval

/-- The rational unit of the product section $s \cdot t$ is the product of the rational units of
$s$ and $t$. -/
@[simp, grind =]
lemma sectionRationalUnit_sectionsMul {D E : CartierDivisor X}
    {s : Γ(D.sheaf, ⊤)} {t : Γ(E.sheaf, ⊤)} (hs : s ≠ 0) (ht : t ≠ 0) :
    (D + E).sectionRationalUnit (sectionsMul_top_ne_zero hs ht) =
      D.sectionRationalUnit hs * E.sectionRationalUnit ht := by
  ext; rw [val_sectionRationalUnit, Units.val_mul, sheafι_app_sectionsMul,
    Scheme.rationalFunctionsEquiv_mulBilin, val_sectionRationalUnit, val_sectionRationalUnit]

/-- **Divisor of zeros** $\mathrm{div}_D(s) = D + \mathrm{div}(q_s)$ of a nonzero global section. -/
def divOfSection (D : CartierDivisor X) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) : CartierDivisor X :=
  D + Scheme.principalCartierDivisor X (D.sectionRationalUnit hs)

/-- Definitional unfolding of `divOfSection`. -/
theorem divOfSection_def (D : CartierDivisor X) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    D.divOfSection hs = D + Scheme.principalCartierDivisor X (D.sectionRationalUnit hs) := by rfl

/-- Equal nonzero global sections of $\mathcal{O}_X(D)$ have the same divisor of zeros. -/
lemma divOfSection_congr (D : CartierDivisor X) {s₁ s₂ : Γ(D.sheaf, ⊤)}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (h : s₁ = s₂) :
    D.divOfSection hs₁ = D.divOfSection hs₂ := by subst h; rfl

/-- If $f$ is a local equation of $D$ at $x$, then $f \cdot q_s$ is a local equation of
$\mathrm{div}_D(s)$ at $x$. -/
theorem isLocalEquationAt_divOfSection {D : CartierDivisor X} {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0)
    {x : X} {f : X.functionFieldˣ} (hf : D.IsLocalEquationAt x f) :
    (D.divOfSection hs).IsLocalEquationAt x (f * D.sectionRationalUnit hs) := by
  rw [divOfSection_def]
  exact hf.mul (isLocalEquationAt_principalCartierDivisor x (D.sectionRationalUnit hs))

/-- For every nonzero global section $s \in \Gamma(X, \mathcal{O}_X(D)) \setminus \{0\}$, the
Cartier divisor $\mathrm{div}_D(s)$ is effective. -/
theorem isEffective_divOfSection (D : CartierDivisor X) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    (D.divOfSection hs).IsEffective := by
  refine isEffective_iff_exists.mpr fun x ↦ ?_
  obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt x
  refine ⟨f * D.sectionRationalUnit hs, isLocalEquationAt_divOfSection hs hf, ?_⟩
  rw [Units.val_mul, val_sectionRationalUnit]
  exact mem_sections.mp (D.sheafι_app_mem ⊤ s) x (Opens.mem_top x) f hf

/-- Nonnegativity $0 \le \mathrm{div}_D(s)$ in the partial order on $\mathrm{CaDiv}(X)$. -/
theorem nonneg_divOfSection (D : CartierDivisor X) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    0 ≤ D.divOfSection hs := nonneg_iff_isEffective.mpr (D.isEffective_divOfSection hs)

/-- The divisor of zeros $\mathrm{div}_D(s)$ lies in the Cartier divisor class of $D$. -/
@[simp]
theorem divisorClass_divOfSection (D : CartierDivisor X) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    divisorClass (D.divOfSection hs) = divisorClass D := by
  rw [divOfSection_def, map_add, divisorClass_principalCartierDivisor, add_zero]

/-- The divisor of zeros $\mathrm{div}_D(s)$ has the same Picard line-bundle class as $D$. -/
@[simp]
theorem toLineBundleClass_divOfSection (D : CartierDivisor X) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    (D.divOfSection hs).toLineBundleClass = D.toLineBundleClass := by
  rw [divOfSection_def, toLineBundleClass_add, toLineBundleClass_principalCartierDivisor, mul_one]

private lemma rationalFunctionsEquiv_sheafι_map_top (D : CartierDivisor X) (W : X.Opens)
    [Nonempty W] (s : Γ(D.sheaf, ⊤)) :
    Scheme.rationalFunctionsEquiv W
        (Scheme.Modules.Hom.app D.sheafι W (D.sheaf.presheaf.map W.leTop.op s)) =
      Scheme.rationalFunctionsEquiv ⊤ (Scheme.Modules.Hom.app D.sheafι ⊤ s) := by
  have hnat := D.sheafι.mapPresheaf.naturality_apply W.leTop.op s
  simp only [Scheme.Modules.mapPresheaf_app] at hnat
  rw [hnat, Scheme.rationalFunctionsEquiv_map]

/-- **Exact open duality $U_{\mathrm{triv}}(\mathrm{div}_D(s)) = X_s$:** the triviality open subset
of $\mathrm{div}_D(s)$ equals the open nonvanishing locus $X_s$ of $s$ in $\mathcal{O}_X(D)$. -/
@[simp]
theorem trivialOpen_divOfSection (D : CartierDivisor X) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    (D.divOfSection hs).trivialOpen = D.sheaf.nonvanishingLocus s := by
  set q := D.sectionRationalUnit hs
  have hq := D.val_sectionRationalUnit hs
  ext x; obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt x
  obtain ⟨V, hxV, hV⟩ := isLocalEquationAt_iff.mp hf; let _ : Nonempty V := ⟨⟨x, hxV⟩⟩
  constructor
  · intro hx
    let W : X.Opens := V ⊓ (D.divOfSection hs).trivialOpen
    have hxW : x ∈ W := ⟨hxV, hx⟩; let _ : Nonempty W := ⟨⟨x, hxW⟩⟩
    have hfW := rationalUnitClass_eq_of_le (W := W) inf_le_left hV
    have hEW : (D.divOfSection hs) |_ W = 0 := le_trivialOpen_iff.mp inf_le_right
    have hfqW : Scheme.rationalUnitClass X W (Additive.ofMul (f * q)) =
        Scheme.rationalUnitClass X W (Additive.ofMul 1) := by
      rw [ofMul_mul, map_add, hfW, ofMul_one, map_zero, ← hEW, divOfSection_def,
        restrict_add_cartierDivisor, Scheme.principalCartierDivisor_restrict]
    obtain ⟨u, hu⟩ := (Scheme.rationalUnitClass_eq_rationalUnitClass_iff X W (f * q) 1).mp hfqW
    rw [mul_one, Scheme.regularUnitToFunctionField_apply] at hu
    have huval : X.germToFunctionField W (u : Γ(X, W)) = (f : X.functionField) * q :=
      congrArg Units.val hu
    refine ((Scheme.Modules.le_nonvanishingLocus_iff s W.leTop).mpr fun W' j ↦ ?_) hxW
    rcases isEmpty_or_nonempty W' with hW' | hW'
    · have hbot : W' = ⊥ := Opens.coe_eq_empty.mp (Set.isEmpty_coe_sort.mp hW')
      have _ : Subsingleton Γ(X, W') :=
        CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hbot)
      have _ : Subsingleton Γ(Scheme.rationalFunctions X, W') :=
        Scheme.subsingleton_rationalFunctions W' hbot
      have _ : Subsingleton Γ(D.sheaf, W') := (D.sheafι_app_injective W').subsingleton
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    · have hfW' := rationalUnitClass_eq_of_le j.le hfW
      let u' : Γ(X, W')ˣ := Units.map (X.presheaf.map j.op).hom.toMonoidHom u
      have hu' : X.germToFunctionField W' (u' : Γ(X, W')) = (f : X.functionField) * q :=
        (X.presheaf.germ_res_apply j (genericPoint X) _ (u : Γ(X, W))).trans huval
      have hsmul (r : Γ(X, W')) : Scheme.rationalFunctionsEquiv W'
          (Scheme.Modules.Hom.app D.sheafι W' (r • D.sheaf.presheaf.map (j ≫ W.leTop).op s)) =
            X.germToFunctionField W' r * q := by
        rw [Scheme.Modules.Hom.app_smul, map_smul, Algebra.smul_def,
          RingHom.algebraMap_toAlgebra, Subsingleton.elim (j ≫ W.leTop) W'.leTop,
          D.rationalFunctionsEquiv_sheafι_map_top W' s, ← hq]
      refine ⟨fun r₁ r₂ hr ↦ ?_, fun m ↦ ?_⟩
      · dsimp only at hr
        exact X.germToFunctionField_injective W'
          (mul_right_cancel₀ q.ne_zero (by rw [← hsmul r₁, ← hsmul r₂, hr]))
      · obtain ⟨c, hc⟩ := (mem_sections_iff_of_rationalUnitClass_eq le_rfl hfW').mp
          (D.sheafι_app_mem W' m)
        refine ⟨c * (↑u'⁻¹ : Γ(X, W')), D.sheafι_app_injective W'
          ((Scheme.rationalFunctionsEquiv W').injective ?_)⟩
        have hinv : X.germToFunctionField W' (↑u'⁻¹ : Γ(X, W')) *
            ((f : X.functionField) * q) = 1 := by rw [← hu', ← map_mul, Units.inv_mul, map_one]
        rw [hsmul, map_mul]
        calc
          X.germToFunctionField W' c * X.germToFunctionField W' (↑u'⁻¹ : Γ(X, W')) * q
            = X.germToFunctionField W' c * ((f⁻¹ : X.functionFieldˣ) * f) *
                X.germToFunctionField W' (↑u'⁻¹ : Γ(X, W')) * q := by rw [Units.inv_mul, mul_one]
          _ = (X.germToFunctionField W' c * (f⁻¹ : X.functionFieldˣ)) *
                (X.germToFunctionField W' (↑u'⁻¹ : Γ(X, W')) * ((f : X.functionField) * q)) := by
              ring
          _ = Scheme.rationalFunctionsEquiv W' (Scheme.Modules.Hom.app D.sheafι W' m) := by
              rw [hinv, mul_one, hc, mul_right_comm, Units.mul_inv, one_mul]
  · intro hx
    let W : X.Opens := V ⊓ D.sheaf.nonvanishingLocus s
    have hxW : x ∈ W := ⟨hxV, hx⟩; let _ : Nonempty W := ⟨⟨x, hxW⟩⟩
    have hfW := rationalUnitClass_eq_of_le (W := W) inf_le_left hV
    obtain ⟨a, ha⟩ := (mem_sections_iff_of_rationalUnitClass_eq le_rfl hfW).mp
      (D.sheafι_app_mem W (D.sheaf.presheaf.map W.leTop.op s))
    rw [D.rationalFunctionsEquiv_sheafι_map_top W s, ← hq] at ha
    have hfinv : (Scheme.rationalFunctionsEquiv W).symm (f⁻¹ : X.functionFieldˣ) ∈ D.sections W :=
      (mem_sections_iff_of_rationalUnitClass_eq le_rfl hfW).mpr ⟨1, by simp⟩
    obtain ⟨b, hb⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
      (U := W) (s := D.sheaf.presheaf.map W.leTop.op s)
      (by rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl inf_le_right)
      (sectionMk _ hfinv)
    have hb' : X.germToFunctionField W b * q = (f⁻¹ : X.functionFieldˣ) := by
      have h1 := congrArg (fun t ↦ Scheme.rationalFunctionsEquiv W
        (Scheme.Modules.Hom.app D.sheafι W t)) hb
      rw [Scheme.Modules.Hom.app_smul, map_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
        D.rationalFunctionsEquiv_sheafι_map_top W s, ← hq, sheafι_app_sectionMk,
        LinearEquiv.apply_symm_apply] at h1
      exact h1
    have hab : a * b = 1 := X.germToFunctionField_injective W <| by
      rw [map_mul, ha, map_one]
      calc
        (f : X.functionField) * q * X.germToFunctionField W b
          = (f : X.functionField) * (X.germToFunctionField W b * q) := by ring
        _ = 1 := by rw [hb', Units.mul_inv]
    let u : Γ(X, W)ˣ := Units.mkOfMulEqOne a b hab
    have hufq : Units.map (X.germToFunctionField W).hom u = f * q := Units.ext ha
    have hEW : (D.divOfSection hs) |_ W = 0 := by
      rw [divOfSection_def, restrict_add_cartierDivisor, ← hfW,
        Scheme.principalCartierDivisor_restrict, ← map_add, ← ofMul_mul, ← hufq,
        Scheme.rationalUnitClass_germToFunctionField_eq_zero]
    exact le_trivialOpen_iff.mpr hEW hxW

/-- **Complement support identity $\mathrm{Supp}(\mathrm{div}_D(s)) = X \setminus X_s$.** -/
@[simp]
theorem support_divOfSection (D : CartierDivisor X) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    (D.divOfSection hs).support = (D.sheaf.nonvanishingLocus s : Set X)ᶜ := by
  rw [support_def, trivialOpen_divOfSection]

/-- **Nowhere-vanishing criterion:** $\mathrm{div}_D(s) = 0$ iff $s$ is nowhere vanishing on $X$. -/
@[simp, grind =]
theorem divOfSection_eq_zero_iff {D : CartierDivisor X} {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    D.divOfSection hs = 0 ↔ D.sheaf.IsNowhereVanishing s := by
  rw [← trivialOpen_eq_top_iff, trivialOpen_divOfSection, Scheme.Modules.isNowhereVanishing_iff]

/-- **Additivity on section products:** $\mathrm{div}_{D + E}(s \cdot t) = \mathrm{div}_D(s) +
\mathrm{div}_E(t)$. -/
@[simp]
theorem divOfSection_sectionsMul {D E : CartierDivisor X}
    {s : Γ(D.sheaf, ⊤)} {t : Γ(E.sheaf, ⊤)} (hs : s ≠ 0) (ht : t ≠ 0) :
    (D + E).divOfSection (sectionsMul_top_ne_zero hs ht) =
      D.divOfSection hs + E.divOfSection ht := by
  rw [divOfSection_def, divOfSection_def, divOfSection_def,
    sectionRationalUnit_sectionsMul hs ht, Scheme.principalCartierDivisor_mul]; abel

/-- Scaling $s$ by a global regular unit $u \in \Gamma(X, \mathcal{O}_X)^\times$ leaves
$\mathrm{div}_D(s)$ unchanged. -/
@[simp]
theorem divOfSection_unit_smul (D : CartierDivisor X) (u : Γ(X, ⊤)ˣ)
    {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    D.divOfSection (unit_smul_ne_zero u hs) = D.divOfSection hs := by
  rw [divOfSection_def, divOfSection_def, D.sectionRationalUnit_unit_smul u hs,
    Scheme.principalCartierDivisor_mul,
    (Scheme.principalCartierDivisor_eq_zero_iff _).mpr ⟨u, rfl⟩, zero_add]

/-- **Global-unit orbit characterization:** $\mathrm{div}_D(s_1) = \mathrm{div}_D(s_2)$ iff
$s_1 = u \cdot s_2$ for some global unit $u \in \Gamma(X, \mathcal{O}_X)^\times$. -/
theorem divOfSection_eq_iff {D : CartierDivisor X} {s₁ s₂ : Γ(D.sheaf, ⊤)}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    D.divOfSection hs₁ = D.divOfSection hs₂ ↔ ∃ u : Γ(X, ⊤)ˣ, s₁ = (u : Γ(X, ⊤)) • s₂ := by
  constructor
  · intro h
    have hprin : Scheme.principalCartierDivisor X
        (D.sectionRationalUnit hs₁ * (D.sectionRationalUnit hs₂)⁻¹) = 0 := by
      rw [Scheme.principalCartierDivisor_mul, Scheme.principalCartierDivisor_inv, ← sub_eq_add_neg,
        sub_eq_zero]
      exact add_left_cancel (by rwa [← divOfSection_def, ← divOfSection_def])
    obtain ⟨u, hu⟩ := (Scheme.principalCartierDivisor_eq_zero_iff _).mp hprin
    refine ⟨u, (sectionRationalUnit_eq_iff hs₁ (unit_smul_ne_zero u hs₂)).mp ?_⟩
    rw [D.sectionRationalUnit_unit_smul u hs₂, hu, inv_mul_cancel_right]
  · rintro ⟨u, hu⟩
    rw [D.divOfSection_congr hs₁ (unit_smul_ne_zero u hs₂) hu, divOfSection_unit_smul]

/-- **Unique global-unit scaling:** whenever $\mathrm{div}_D(s_1) = \mathrm{div}_D(s_2)$, there is
a unique global unit $u \in \Gamma(X, \mathcal{O}_X)^\times$ such that $s_1 = u \cdot s_2$. -/
theorem existsUnique_unit_smul_of_divOfSection_eq {D : CartierDivisor X}
    {s₁ s₂ : Γ(D.sheaf, ⊤)} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (h : D.divOfSection hs₁ = D.divOfSection hs₂) :
    ∃! u : Γ(X, ⊤)ˣ, s₁ = (u : Γ(X, ⊤)) • s₂ := by
  obtain ⟨u, hu⟩ := (divOfSection_eq_iff hs₁ hs₂).mp h
  exact ⟨u, hu, fun v hv ↦ Units.ext (smul_left_injective_of_ne_zero hs₂ (hv.symm.trans hu))⟩

/-! ### Part 2: Complete Cartier Linear Systems and Bijection Theorems -/

/-- **Complete Cartier linear system** $\lvert D \rvert = \{E \in \mathrm{CaDiv}(X) \mid E \ge 0
\text{ and } \mathrm{cl}(E) = \mathrm{cl}(D)\}$. -/
def completeLinearSystem (D : CartierDivisor X) : Set (CartierDivisor X) :=
  {E | E.IsEffective ∧ divisorClass E = divisorClass D}

/-- Definitional unfolding of `completeLinearSystem`. -/
theorem completeLinearSystem_def (D : CartierDivisor X) :
    D.completeLinearSystem = {E | E.IsEffective ∧ divisorClass E = divisorClass D} := by rfl

/-- $E \in \lvert D \rvert$ iff $E$ is effective and $\mathrm{cl}(E) = \mathrm{cl}(D)$. -/
@[simp, grind =]
lemma mem_completeLinearSystem_iff {D E : CartierDivisor X} :
    E ∈ D.completeLinearSystem ↔ E.IsEffective ∧ divisorClass E = divisorClass D := Iff.rfl

/-- $E \in \lvert D \rvert$ iff $0 \le E$ and $E = D + \mathrm{div}(q)$ for some
$q \in K(X)^\times$. -/
theorem mem_completeLinearSystem_iff_nonneg_and_exists_principal {D E : CartierDivisor X} :
    E ∈ D.completeLinearSystem ↔
      0 ≤ E ∧ ∃ q : X.functionFieldˣ, E = D + Scheme.principalCartierDivisor X q := by
  rw [mem_completeLinearSystem_iff, nonneg_iff_isEffective, divisorClass_eq_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨q, hq⟩ ↦ ⟨q, by rw [hq]; abel⟩, fun ⟨q, hq⟩ ↦ ⟨q, by rw [hq]; abel⟩⟩

/-- Membership in $\lvert D \rvert$ via equality in `LineBundleClass X`. -/
theorem mem_completeLinearSystem_iff_toLineBundleClass {D E : CartierDivisor X} :
    E ∈ D.completeLinearSystem ↔ E.IsEffective ∧ E.toLineBundleClass = D.toLineBundleClass := by
  rw [mem_completeLinearSystem_iff, ← (classGroupAddEquivLineBundleClass X).injective.eq_iff,
    classGroupAddEquivLineBundleClass_divisorClass, classGroupAddEquivLineBundleClass_divisorClass,
    Additive.ofMul.injective.eq_iff]

/-- Every effective Cartier divisor $D$ belongs to $\lvert D \rvert$. -/
theorem self_mem_completeLinearSystem {D : CartierDivisor X} (hD : D.IsEffective) :
    D ∈ D.completeLinearSystem := ⟨hD, rfl⟩

/-- The zero Cartier divisor belongs to $\lvert 0 \rvert$. -/
theorem zero_mem_completeLinearSystem_zero :
    (0 : CartierDivisor X) ∈ (0 : CartierDivisor X).completeLinearSystem := ⟨isEffective_zero, rfl⟩

/-- For any nonzero global section $s$ of $\mathcal{O}_X(D)$, $\mathrm{div}_D(s) \in
\lvert D \rvert$. -/
theorem divOfSection_mem_completeLinearSystem (D : CartierDivisor X)
    {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    D.divOfSection hs ∈ D.completeLinearSystem :=
  ⟨D.isEffective_divOfSection hs, D.divisorClass_divOfSection hs⟩

/-- Linearly equivalent Cartier divisors have identical complete linear systems. -/
theorem completeLinearSystem_eq_of_divisorClass_eq {D E : CartierDivisor X}
    (h : divisorClass D = divisorClass E) : D.completeLinearSystem = E.completeLinearSystem := by
  ext F; rw [mem_completeLinearSystem_iff, mem_completeLinearSystem_iff, h]

/-- Cartier divisors with equal line-bundle classes have identical complete linear systems. -/
theorem completeLinearSystem_eq_of_toLineBundleClass_eq {D E : CartierDivisor X}
    (h : D.toLineBundleClass = E.toLineBundleClass) :
    D.completeLinearSystem = E.completeLinearSystem :=
  completeLinearSystem_eq_of_divisorClass_eq <| (classGroupAddEquivLineBundleClass X).injective <|
    by simp [h]

/-- Translating $D$ by a principal Cartier divisor leaves $\lvert D \rvert$ unchanged. -/
@[simp]
theorem completeLinearSystem_add_principalCartierDivisor (D : CartierDivisor X)
    (f : X.functionFieldˣ) :
    (D + Scheme.principalCartierDivisor X f).completeLinearSystem = D.completeLinearSystem :=
  completeLinearSystem_eq_of_divisorClass_eq (by simp)

/-- Addition of Cartier divisors sends $\lvert D_1 \rvert \times \lvert D_2 \rvert$ into
$\lvert D_1 + D_2 \rvert$. -/
theorem add_mem_completeLinearSystem {D₁ D₂ E₁ E₂ : CartierDivisor X}
    (h₁ : E₁ ∈ D₁.completeLinearSystem) (h₂ : E₂ ∈ D₂.completeLinearSystem) :
    E₁ + E₂ ∈ (D₁ + D₂).completeLinearSystem :=
  ⟨h₁.1.add h₂.1, by rw [map_add, map_add, h₁.2, h₂.2]⟩

/-- **Surjectivity of `divOfSection` onto $\lvert D \rvert$:** every $E \in \lvert D \rvert$ equals
$\mathrm{div}_D(s)$ for some $s \in \Gamma(X, \mathcal{O}_X(D)) \setminus \{0\}$. -/
theorem exists_divOfSection_eq_of_mem_completeLinearSystem {D E : CartierDivisor X}
    (hE : E ∈ D.completeLinearSystem) :
    ∃ (s : Γ(D.sheaf, ⊤)) (hs : s ≠ 0), D.divOfSection hs = E := by
  obtain ⟨hEeff, q, rfl⟩ := mem_completeLinearSystem_iff_nonneg_and_exists_principal.mp hE
  rw [nonneg_iff_isEffective] at hEeff
  have hmem : (Scheme.rationalFunctionsEquiv ⊤).symm (q : X.functionField) ∈ D.sections ⊤ := by
    refine mem_sections_iff_exists.mpr fun x _ ↦ ?_
    obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt x
    obtain ⟨g, hg, hgreg⟩ := isEffective_iff_exists.mp hEeff x
    refine ⟨f, hf, ?_⟩
    rw [LinearEquiv.apply_symm_apply, ← Units.val_mul]
    simpa only [mul_one] using
      ((hf.mul (isLocalEquationAt_principalCartierDivisor x q)).mul_mem_range_iff hg 1).mpr
        (by simpa only [mul_one] using hgreg)
  let s : Γ(D.sheaf, ⊤) := sectionMk _ hmem
  have hs : s ≠ 0 := fun h0 ↦ q.ne_zero <| by
    have h1 := congrArg
      (fun t ↦ Scheme.rationalFunctionsEquiv ⊤ (Scheme.Modules.Hom.app D.sheafι ⊤ t)) h0
    simpa only [s, sheafι_app_sectionMk, LinearEquiv.apply_symm_apply,
      map_zero (Scheme.Modules.Hom.app D.sheafι ⊤).hom, map_zero] using h1
  have hq : D.sectionRationalUnit hs = q := Units.ext <| by
    rw [val_sectionRationalUnit, sheafι_app_sectionMk, LinearEquiv.apply_symm_apply]
  exact ⟨s, hs, by rw [divOfSection_def, hq]⟩

/-- Equivalence relation on $\{s \in \Gamma(X, \mathcal{O}_X(D)) \mid s \ne 0\}$ identifying
$\Gamma(X, \mathcal{O}_X)^\times$-multiples. -/
@[instance_reducible]
def globalUnitOrbitSetoid (D : CartierDivisor X) : Setoid {s : Γ(D.sheaf, ⊤) // s ≠ 0} where
  r s₁ s₂ := ∃ u : Γ(X, ⊤)ˣ, s₁.1 = (u : Γ(X, ⊤)) • s₂.1
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp⟩
      symm := fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by rw [hu, smul_smul, Units.inv_mul, one_smul]⟩
      trans := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u * v, by rw [hu, hv, Units.val_mul, mul_smul]⟩ }

/-- Two nonzero global sections of $\mathcal{O}_X(D)$ are equivalent in `globalUnitOrbitSetoid`
iff they differ by a global unit $u \in \Gamma(X, \mathcal{O}_X)^\times$. -/
@[grind =]
lemma globalUnitOrbitSetoid_rel_iff {D : CartierDivisor X}
    {s₁ s₂ : {s : Γ(D.sheaf, ⊤) // s ≠ 0}} :
    @HasEquiv.Equiv _ (@instHasEquivOfSetoid _ D.globalUnitOrbitSetoid) s₁ s₂ ↔
      ∃ u : Γ(X, ⊤)ˣ, s₁.1 = (u : Γ(X, ⊤)) • s₂.1 := Iff.rfl

/-- Two quotient classes in `Quotient D.globalUnitOrbitSetoid` coincide iff their representatives
differ by a global unit $u \in \Gamma(X, \mathcal{O}_X)^\times$. -/
lemma globalUnitOrbit_mk_eq_mk_iff {D : CartierDivisor X}
    {s₁ s₂ : {s : Γ(D.sheaf, ⊤) // s ≠ 0}} :
    Quotient.mk D.globalUnitOrbitSetoid s₁ = Quotient.mk D.globalUnitOrbitSetoid s₂ ↔
      ∃ u : Γ(X, ⊤)ˣ, s₁.1 = (u : Γ(X, ⊤)) • s₂.1 := Quotient.eq

/-- **Canonical bijection $(\Gamma(X, \mathcal{O}_X(D)) \setminus \{0\}) /
\Gamma(X, \mathcal{O}_X)^\times \simeq \lvert D \rvert$** via $[s] \mapsto \mathrm{div}_D(s)$. -/
def sectionQuotientEquivCompleteLinearSystem (D : CartierDivisor X) :
    Quotient D.globalUnitOrbitSetoid ≃ D.completeLinearSystem :=
  Equiv.ofBijective
    (Quotient.lift
      (fun s : {s : Γ(D.sheaf, ⊤) // s ≠ 0} ↦
        ⟨D.divOfSection s.2, D.divOfSection_mem_completeLinearSystem s.2⟩)
      fun s₁ s₂ h ↦ Subtype.ext ((divOfSection_eq_iff s₁.2 s₂.2).mpr h))
    ⟨Quotient.ind₂ fun s₁ s₂ h ↦
        Quotient.sound ((divOfSection_eq_iff s₁.2 s₂.2).mp (congrArg Subtype.val h)),
      fun ⟨E, hE⟩ ↦ by
        obtain ⟨s, hs, hdiv⟩ := exists_divOfSection_eq_of_mem_completeLinearSystem hE
        exact ⟨Quotient.mk D.globalUnitOrbitSetoid ⟨s, hs⟩, Subtype.ext hdiv⟩⟩

/-- Definitional evaluation of `sectionQuotientEquivCompleteLinearSystem` on quotient classes. -/
theorem sectionQuotientEquivCompleteLinearSystem_def (D : CartierDivisor X)
    (s : {s : Γ(D.sheaf, ⊤) // s ≠ 0}) :
    D.sectionQuotientEquivCompleteLinearSystem (Quotient.mk D.globalUnitOrbitSetoid s) =
      ⟨D.divOfSection s.2, D.divOfSection_mem_completeLinearSystem s.2⟩ := by rfl

/-- Evaluating `sectionQuotientEquivCompleteLinearSystem` on $[s]$ yields $\mathrm{div}_D(s)$. -/
@[simp, grind =]
lemma sectionQuotientEquivCompleteLinearSystem_mk (D : CartierDivisor X)
    (s : {s : Γ(D.sheaf, ⊤) // s ≠ 0}) :
    (D.sectionQuotientEquivCompleteLinearSystem
      (Quotient.mk D.globalUnitOrbitSetoid s) : CartierDivisor X) = D.divOfSection s.2 := by rfl

/-- The inverse of `sectionQuotientEquivCompleteLinearSystem` sends $\mathrm{div}_D(s)$ back to
the orbit class $[s]$. -/
@[simp, grind =]
lemma sectionQuotientEquivCompleteLinearSystem_symm_divOfSection (D : CartierDivisor X)
    {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    D.sectionQuotientEquivCompleteLinearSystem.symm
        ⟨D.divOfSection hs, D.divOfSection_mem_completeLinearSystem hs⟩ =
      Quotient.mk D.globalUnitOrbitSetoid ⟨s, hs⟩ := by
  apply D.sectionQuotientEquivCompleteLinearSystem.injective; ext; simp

/-- $\lvert D \rvert$ is nonempty iff $\Gamma(X, \mathcal{O}_X(D))$ is nontrivial. -/
theorem nonempty_completeLinearSystem_iff (D : CartierDivisor X) :
    D.completeLinearSystem.Nonempty ↔ Nontrivial Γ(D.sheaf, ⊤) := by
  rw [← Set.nonempty_coe_sort, ← D.sectionQuotientEquivCompleteLinearSystem.nonempty_congr,
    nontrivial_iff_exists_ne (0 : Γ(D.sheaf, ⊤))]
  exact ⟨fun ⟨q⟩ ↦ let ⟨s, _⟩ := Quotient.exists_rep q; ⟨s.1, s.2⟩,
    fun ⟨s, hs⟩ ↦ ⟨Quotient.mk _ ⟨s, hs⟩⟩⟩

/-- $\lvert D \rvert$ is empty iff $\Gamma(X, \mathcal{O}_X(D))$ is a subsingleton (`= {0}`). -/
@[simp, grind =]
theorem completeLinearSystem_eq_empty_iff (D : CartierDivisor X) :
    D.completeLinearSystem = ∅ ↔ Subsingleton Γ(D.sheaf, ⊤) := by
  rw [← Set.not_nonempty_iff_eq_empty, nonempty_completeLinearSystem_iff,
    not_nontrivial_iff_subsingleton]

section Projectivization

variable {k : Type*} [Field k] [Algebra k Γ(X, ⊤)]

/-- When $k \to \Gamma(X, \mathcal{O}_X)$ is bijective, $\mathbb{P}_k(\Gamma(X, \mathcal{O}_X(D)))$
identifies canonically with the $\Gamma(X, \mathcal{O}_X)^\times$-orbit quotient. -/
def projectivizationEquivSectionQuotient (D : CartierDivisor X)
    [Module k Γ(D.sheaf, ⊤)] [IsScalarTower k Γ(X, ⊤) Γ(D.sheaf, ⊤)]
    (hk : Function.Bijective (algebraMap k Γ(X, ⊤))) :
    Projectivization k Γ(D.sheaf, ⊤) ≃ Quotient D.globalUnitOrbitSetoid where
  toFun := Projectivization.lift (fun s ↦ Quotient.mk D.globalUnitOrbitSetoid s) fun a b t h ↦ by
    have ht : t ≠ 0 := fun h0 ↦ a.2 (by rw [h, h0, zero_smul])
    let u : Γ(X, ⊤)ˣ := Units.map (algebraMap k Γ(X, ⊤)).toMonoidHom (Units.mk0 t ht)
    exact Quotient.sound ⟨u, h.trans (algebraMap_smul Γ(X, ⊤) t b.1).symm⟩
  invFun := Quotient.lift (fun s ↦ Projectivization.mk k s.1 s.2) fun s₁ s₂ ⟨u, hu⟩ ↦ by
    let e : k ≃+* Γ(X, ⊤) := RingEquiv.ofBijective (algebraMap k Γ(X, ⊤)) hk
    let c : kˣ := Units.map e.symm.toRingHom.toMonoidHom u
    refine (Projectivization.mk_eq_mk_iff k s₁.1 s₂.1 s₁.2 s₂.2).mpr ⟨c, ?_⟩
    have hc : algebraMap k Γ(X, ⊤) (c : k) = (u : Γ(X, ⊤)) := e.apply_symm_apply (u : Γ(X, ⊤))
    calc
      c • s₂.1 = (c : k) • s₂.1 := Units.smul_def c s₂.1
      _ = algebraMap k Γ(X, ⊤) (c : k) • s₂.1 := (algebraMap_smul Γ(X, ⊤) (c : k) s₂.1).symm
      _ = s₁.1 := by rw [hc, ← hu]
  left_inv p := by induction p using Projectivization.ind with | h _ _ => rfl
  right_inv q := by induction q using Quotient.ind with | _ _ => rfl

/-- Definitional evaluation of `projectivizationEquivSectionQuotient` on `Projectivization.mk`. -/
theorem projectivizationEquivSectionQuotient_def (D : CartierDivisor X)
    [Module k Γ(D.sheaf, ⊤)] [IsScalarTower k Γ(X, ⊤) Γ(D.sheaf, ⊤)]
    (hk : Function.Bijective (algebraMap k Γ(X, ⊤))) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    D.projectivizationEquivSectionQuotient hk (Projectivization.mk k s hs) =
      Quotient.mk D.globalUnitOrbitSetoid ⟨s, hs⟩ := by rfl

/-- `projectivizationEquivSectionQuotient` sends a line $[s]$ to the orbit class of $s$. -/
@[simp, grind =]
lemma projectivizationEquivSectionQuotient_mk (D : CartierDivisor X)
    [Module k Γ(D.sheaf, ⊤)] [IsScalarTower k Γ(X, ⊤) Γ(D.sheaf, ⊤)]
    (hk : Function.Bijective (algebraMap k Γ(X, ⊤))) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    D.projectivizationEquivSectionQuotient hk (Projectivization.mk k s hs) =
      Quotient.mk D.globalUnitOrbitSetoid ⟨s, hs⟩ := by rfl

/-- `projectivizationEquivSectionQuotient.symm` sends an orbit class $[s]$ to the line $[s]$. -/
@[simp, grind =]
lemma projectivizationEquivSectionQuotient_symm_mk (D : CartierDivisor X)
    [Module k Γ(D.sheaf, ⊤)] [IsScalarTower k Γ(X, ⊤) Γ(D.sheaf, ⊤)]
    (hk : Function.Bijective (algebraMap k Γ(X, ⊤))) (s : {s : Γ(D.sheaf, ⊤) // s ≠ 0}) :
    (D.projectivizationEquivSectionQuotient hk).symm (Quotient.mk D.globalUnitOrbitSetoid s) =
      Projectivization.mk k s.1 s.2 := by rfl

/-- **Projective-space parameterization $\mathbb{P}_k(\Gamma(X, \mathcal{O}_X(D))) \simeq
\lvert D \rvert$** when $k \to \Gamma(X, \mathcal{O}_X)$ is bijective. -/
def projectivizationEquivCompleteLinearSystem (D : CartierDivisor X)
    [Module k Γ(D.sheaf, ⊤)] [IsScalarTower k Γ(X, ⊤) Γ(D.sheaf, ⊤)]
    (hk : Function.Bijective (algebraMap k Γ(X, ⊤))) :
    Projectivization k Γ(D.sheaf, ⊤) ≃ D.completeLinearSystem :=
  (D.projectivizationEquivSectionQuotient hk).trans D.sectionQuotientEquivCompleteLinearSystem

/-- Definitional unfolding of `projectivizationEquivCompleteLinearSystem`. -/
theorem projectivizationEquivCompleteLinearSystem_def (D : CartierDivisor X)
    [Module k Γ(D.sheaf, ⊤)] [IsScalarTower k Γ(X, ⊤) Γ(D.sheaf, ⊤)]
    (hk : Function.Bijective (algebraMap k Γ(X, ⊤))) :
    D.projectivizationEquivCompleteLinearSystem hk =
      (D.projectivizationEquivSectionQuotient hk).trans
        D.sectionQuotientEquivCompleteLinearSystem := by rfl

/-- `projectivizationEquivCompleteLinearSystem` sends a line $[s]$ to $\mathrm{div}_D(s)$. -/
@[simp, grind =]
lemma projectivizationEquivCompleteLinearSystem_mk (D : CartierDivisor X)
    [Module k Γ(D.sheaf, ⊤)] [IsScalarTower k Γ(X, ⊤) Γ(D.sheaf, ⊤)]
    (hk : Function.Bijective (algebraMap k Γ(X, ⊤))) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    (D.projectivizationEquivCompleteLinearSystem hk
      (Projectivization.mk k s hs) : CartierDivisor X) = D.divOfSection hs := by rfl

/-- The inverse of `projectivizationEquivCompleteLinearSystem` sends $\mathrm{div}_D(s)$ back to
the projective line $[s]$. -/
@[simp, grind =]
lemma projectivizationEquivCompleteLinearSystem_symm_divOfSection (D : CartierDivisor X)
    [Module k Γ(D.sheaf, ⊤)] [IsScalarTower k Γ(X, ⊤) Γ(D.sheaf, ⊤)]
    (hk : Function.Bijective (algebraMap k Γ(X, ⊤))) {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    (D.projectivizationEquivCompleteLinearSystem hk).symm
        ⟨D.divOfSection hs, D.divOfSection_mem_completeLinearSystem hs⟩ =
      Projectivization.mk k s hs := by
  apply (D.projectivizationEquivCompleteLinearSystem hk).injective; ext; simp

end Projectivization

/-- Specialization of `projectivizationEquivCompleteLinearSystem` to an integral $k$-scheme $X$
(`[X.Over (Spec (.of k))]`) whose structure map $k \to \Gamma(X, \mathcal{O}_X)$ is bijective. -/
def projectivizationEquivCompleteLinearSystemOfOver {k : Type u} [Field k]
    [X.Over (Spec (.of k))] (D : CartierDivisor X)
    (hk : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X)) :
    Projectivization k Γ(D.sheaf, ⊤) ≃ D.completeLinearSystem :=
  let _ : Algebra k Γ(X, ⊤) := (Scheme.Modules.baseRingToGlobalSections k X).toAlgebra
  have _ : IsScalarTower k Γ(X, ⊤) Γ(D.sheaf, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  D.projectivizationEquivCompleteLinearSystem hk

/-- Definitional evaluation of `projectivizationEquivCompleteLinearSystemOfOver` on lines. -/
theorem projectivizationEquivCompleteLinearSystemOfOver_def {k : Type u} [Field k]
    [X.Over (Spec (.of k))] (D : CartierDivisor X)
    (hk : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X))
    {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    (D.projectivizationEquivCompleteLinearSystemOfOver hk
      (Projectivization.mk k s hs) : CartierDivisor X) = D.divOfSection hs := by rfl

/-- `projectivizationEquivCompleteLinearSystemOfOver` sends a line $[s]$ to $\mathrm{div}_D(s)$. -/
@[simp, grind =]
lemma projectivizationEquivCompleteLinearSystemOfOver_mk {k : Type u} [Field k]
    [X.Over (Spec (.of k))] (D : CartierDivisor X)
    (hk : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X))
    {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    (D.projectivizationEquivCompleteLinearSystemOfOver hk
      (Projectivization.mk k s hs) : CartierDivisor X) = D.divOfSection hs := by rfl

/-- The inverse of `projectivizationEquivCompleteLinearSystemOfOver` sends $\mathrm{div}_D(s)$
back to the projective line $[s]$. -/
@[simp, grind =]
lemma projectivizationEquivCompleteLinearSystemOfOver_symm_divOfSection {k : Type u} [Field k]
    [X.Over (Spec (.of k))] (D : CartierDivisor X)
    (hk : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X))
    {s : Γ(D.sheaf, ⊤)} (hs : s ≠ 0) :
    (D.projectivizationEquivCompleteLinearSystemOfOver hk).symm
        ⟨D.divOfSection hs, D.divOfSection_mem_completeLinearSystem hs⟩ =
      Projectivization.mk k s hs := by
  apply (D.projectivizationEquivCompleteLinearSystemOfOver hk).injective; ext; simp

/-! ### Part 3: Base Locus and Equivalence of Base-Point-Freeness with Global Generation -/

/-- **Base locus** $\mathrm{Bs}\lvert D \rvert = \bigcap_{E \in \lvert D \rvert} \mathrm{Supp}(E)$
of the complete Cartier linear system $\lvert D \rvert$. -/
def baseLocus (D : CartierDivisor X) : Set X := ⋂ E ∈ D.completeLinearSystem, E.support

/-- Definitional unfolding of `baseLocus`. -/
theorem baseLocus_def (D : CartierDivisor X) :
    D.baseLocus = ⋂ E ∈ D.completeLinearSystem, E.support := by rfl

/-- A point $x \in X$ lies in $\mathrm{Bs}\lvert D \rvert$ iff $x \in \mathrm{Supp}(E)$ for
every $E \in \lvert D \rvert$. -/
@[grind =]
lemma mem_baseLocus_iff {D : CartierDivisor X} {x : X} :
    x ∈ D.baseLocus ↔ ∀ E ∈ D.completeLinearSystem, x ∈ E.support := Set.mem_iInter₂

/-- The base locus $\mathrm{Bs}\lvert D \rvert$ is closed in $X$. -/
theorem isClosed_baseLocus (D : CartierDivisor X) : IsClosed D.baseLocus :=
  isClosed_biInter fun E _ ↦ E.isClosed_support

/-- Every member $E \in \lvert D \rvert$ contains $\mathrm{Bs}\lvert D \rvert$ in its support. -/
theorem baseLocus_subset_support {D E : CartierDivisor X} (hE : E ∈ D.completeLinearSystem) :
    D.baseLocus ⊆ E.support := Set.biInter_subset_of_mem hE

/-- Whenever $\lvert D \rvert$ is nonempty, $\eta \notin \mathrm{Bs}\lvert D \rvert$. -/
theorem genericPoint_notMem_baseLocus_of_nonempty {D : CartierDivisor X}
    (h : D.completeLinearSystem.Nonempty) : genericPoint X ∉ D.baseLocus :=
  let ⟨E, hE⟩ := h; fun hη ↦ genericPoint_notMem_support E (baseLocus_subset_support hE hη)

/-- $\mathrm{Bs}\lvert D \rvert = X$ iff $\Gamma(X, \mathcal{O}_X(D))$ is a subsingleton. -/
@[simp, grind =]
theorem baseLocus_eq_univ_iff {D : CartierDivisor X} :
    D.baseLocus = Set.univ ↔ Subsingleton Γ(D.sheaf, ⊤) := by
  rw [← completeLinearSystem_eq_empty_iff]
  refine ⟨fun h ↦ Set.not_nonempty_iff_eq_empty.mp fun hne ↦ ?_, fun h ↦ by simp [baseLocus_def, h]⟩
  exact genericPoint_notMem_baseLocus_of_nonempty hne (h ▸ Set.mem_univ _)

/-- A Cartier divisor $D$ is *base-point-free* when $\mathrm{Bs}\lvert D \rvert = \emptyset$. -/
def IsBasePointFree (D : CartierDivisor X) : Prop := D.baseLocus = ∅

/-- Definitional unfolding of `IsBasePointFree`. -/
theorem isBasePointFree_def (D : CartierDivisor X) :
    D.IsBasePointFree = (D.baseLocus = ∅) := by rfl

/-- A Cartier divisor $D$ is base-point-free iff its base locus is empty. -/
@[simp, grind =]
lemma isBasePointFree_iff {D : CartierDivisor X} :
    D.IsBasePointFree ↔ D.baseLocus = ∅ := Iff.rfl

/-- **Pointwise non-base-point criterion:** $x \notin \mathrm{Bs}\lvert D \rvert$ iff there exists
a global section $s \in \Gamma(X, \mathcal{O}_X(D))$ such that $x \in X_s$. -/
theorem notMem_baseLocus_iff {D : CartierDivisor X} {x : X} :
    x ∉ D.baseLocus ↔ ∃ s : Γ(D.sheaf, ⊤), x ∈ D.sheaf.nonvanishingLocus s := by
  rw [mem_baseLocus_iff]; push Not
  constructor
  · rintro ⟨E, hE, hxE⟩
    obtain ⟨s, hs, rfl⟩ := exists_divOfSection_eq_of_mem_completeLinearSystem hE
    rw [support_divOfSection, Set.mem_compl_iff, SetLike.mem_coe, not_not] at hxE
    exact ⟨s, hxE⟩
  · rintro ⟨s, hxs⟩
    have hs : s ≠ 0 := fun h0 ↦ by rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hxs; exact hxs
    refine ⟨D.divOfSection hs, D.divOfSection_mem_completeLinearSystem hs, ?_⟩
    rw [support_divOfSection, Set.mem_compl_iff, SetLike.mem_coe, not_not]; exact hxs

/-- $\mathrm{Bs}\lvert D \rvert$ is the complement of $\bigcup_{s \in \Gamma(X, \mathcal{O}_X(D))}
X_s$. -/
theorem baseLocus_eq_compl_iSup_nonvanishingLocus (D : CartierDivisor X) :
    D.baseLocus = ((⨆ s : Γ(D.sheaf, ⊤), D.sheaf.nonvanishingLocus s : X.Opens) : Set X)ᶜ := by
  ext x
  rw [← not_iff_not, notMem_baseLocus_iff, Set.mem_compl_iff, SetLike.mem_coe, not_not,
    Opens.mem_iSup]

/-- **Equivalence of base-point-freeness and global generation:** $D$ is base-point-free iff the
invertible sheaf $\mathcal{O}_X(D)$ is globally generated on $X$. -/
theorem isBasePointFree_iff_isGloballyGenerated {D : CartierDivisor X} :
    D.IsBasePointFree ↔ D.toInvertibleSheaf.IsGloballyGenerated := by
  let e : D.sheaf ≅ D.toInvertibleSheaf.obj := eqToIso (toInvertibleSheaf_obj D).symm
  rw [isBasePointFree_iff, Set.eq_empty_iff_forall_notMem, InvertibleSheaf.isGloballyGenerated_iff]
  refine forall_congr' fun x ↦ notMem_baseLocus_iff.trans ?_
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨e.hom.app ⊤ s, (Scheme.Modules.nonvanishingLocus_hom_app e s).symm ▸ hs⟩,
    fun ⟨t, ht⟩ ↦ ⟨e.symm.hom.app ⊤ t,
      (Scheme.Modules.nonvanishingLocus_hom_app e.symm t).symm ▸ ht⟩⟩

/-- Linearly equivalent Cartier divisors have identical base loci. -/
theorem baseLocus_eq_of_divisorClass_eq {D E : CartierDivisor X}
    (h : divisorClass D = divisorClass E) : D.baseLocus = E.baseLocus := by
  rw [baseLocus_def, baseLocus_def, completeLinearSystem_eq_of_divisorClass_eq h]

/-- Cartier divisors with equal line-bundle classes have identical base loci. -/
theorem baseLocus_eq_of_toLineBundleClass_eq {D E : CartierDivisor X}
    (h : D.toLineBundleClass = E.toLineBundleClass) : D.baseLocus = E.baseLocus := by
  rw [baseLocus_def, baseLocus_def, completeLinearSystem_eq_of_toLineBundleClass_eq h]

/-- Base-point-freeness is invariant across linear equivalence of Cartier divisors. -/
theorem isBasePointFree_iff_of_divisorClass_eq {D E : CartierDivisor X}
    (h : divisorClass D = divisorClass E) : D.IsBasePointFree ↔ E.IsBasePointFree := by
  rw [isBasePointFree_iff, isBasePointFree_iff, baseLocus_eq_of_divisorClass_eq h]

/-- Base-point-freeness depends only on the Picard line-bundle class of $D$. -/
theorem isBasePointFree_iff_of_toLineBundleClass_eq {D E : CartierDivisor X}
    (h : D.toLineBundleClass = E.toLineBundleClass) : D.IsBasePointFree ↔ E.IsBasePointFree := by
  rw [isBasePointFree_iff, isBasePointFree_iff, baseLocus_eq_of_toLineBundleClass_eq h]

/-- The zero Cartier divisor has empty base locus. -/
@[simp]
theorem baseLocus_zero : (0 : CartierDivisor X).baseLocus = ∅ :=
  Set.subset_empty_iff.mp
    ((baseLocus_subset_support zero_mem_completeLinearSystem_zero).trans support_zero.subset)

/-- The zero Cartier divisor is base-point-free. -/
theorem IsBasePointFree.zero : (0 : CartierDivisor X).IsBasePointFree :=
  isBasePointFree_iff.mpr baseLocus_zero

/-- Every principal Cartier divisor has empty base locus. -/
@[simp]
theorem baseLocus_principalCartierDivisor (f : X.functionFieldˣ) :
    (Scheme.principalCartierDivisor X f).baseLocus = ∅ := by
  have hcl : divisorClass (Scheme.principalCartierDivisor X f) =
      divisorClass (0 : CartierDivisor X) := by simp
  rw [baseLocus_eq_of_divisorClass_eq hcl, baseLocus_zero]

/-- Every principal Cartier divisor is base-point-free. -/
theorem isBasePointFree_principalCartierDivisor (f : X.functionFieldˣ) :
    (Scheme.principalCartierDivisor X f).IsBasePointFree :=
  isBasePointFree_iff.mpr (baseLocus_principalCartierDivisor f)

/-- Subadditivity of base loci: $\mathrm{Bs}\lvert D + E \rvert \subseteq
\mathrm{Bs}\lvert D \rvert \cup \mathrm{Bs}\lvert E \rvert$. -/
theorem baseLocus_add_subset (D E : CartierDivisor X) :
    (D + E).baseLocus ⊆ D.baseLocus ∪ E.baseLocus := fun x hx ↦ by
  by_contra hnot
  rw [Set.mem_union, not_or, mem_baseLocus_iff, mem_baseLocus_iff] at hnot
  push Not at hnot
  obtain ⟨⟨D', hD', hxD'⟩, ⟨E', hE', hxE'⟩⟩ := hnot
  exact (support_add_subset D' E' (mem_baseLocus_iff.mp hx (D' + E')
    (add_mem_completeLinearSystem hD' hE'))).elim hxD' hxE'

/-- The sum of two base-point-free Cartier divisors is base-point-free. -/
theorem IsBasePointFree.add {D E : CartierDivisor X}
    (hD : D.IsBasePointFree) (hE : E.IsBasePointFree) : (D + E).IsBasePointFree :=
  isBasePointFree_iff.mpr <| Set.subset_empty_iff.mp <|
    (baseLocus_add_subset D E).trans (by rw [hD, hE, Set.union_self])

/-- Every base-point-free Cartier divisor on an integral scheme has nonempty $\lvert D \rvert$. -/
theorem IsBasePointFree.nonempty_completeLinearSystem {D : CartierDivisor X}
    (hD : D.IsBasePointFree) : D.completeLinearSystem.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have huniv : D.baseLocus = Set.univ := by simp [baseLocus_def, hempty]
  exact Set.notMem_empty (genericPoint X) (hD ▸ huniv ▸ Set.mem_univ _)

/-- Every base-point-free Cartier divisor on an integral scheme admits a nonzero global section. -/
theorem IsBasePointFree.nontrivial_sections_top {D : CartierDivisor X} (hD : D.IsBasePointFree) :
    Nontrivial Γ(D.sheaf, ⊤) :=
  (nonempty_completeLinearSystem_iff D).mp hD.nonempty_completeLinearSystem

/-! ### Part 4: Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section SpecIntWitnesses

/-- The group of Cartier divisors on $\mathrm{Spec}\,\mathbb{Z}$ is nontrivial. -/
scoped instance instNontrivialCartierDivisorSpecInt : Nontrivial (CartierDivisor (Spec (.of ℤ))) :=
  ⟨⟨cartierDivTwoSpecInt, 0, cartierDivTwoSpecInt_pos.ne'⟩⟩

/-- Positive witness: $\lvert \mathrm{div}(2) \rvert$ on $\mathrm{Spec}\,\mathbb{Z}$ is nonempty. -/
theorem nonempty_completeLinearSystem_cartierDivTwoSpecInt :
    cartierDivTwoSpecInt.completeLinearSystem.Nonempty :=
  ⟨cartierDivTwoSpecInt, self_mem_completeLinearSystem
    (nonneg_iff_isEffective.mp cartierDivTwoSpecInt_pos.le)⟩

/-- Nontriviality witness for $\lvert \mathrm{div}(2) \rvert$ on $\mathrm{Spec}\,\mathbb{Z}$. -/
scoped instance instNontrivialCompleteLinearSystemCartierDivTwoSpecInt :
    Nontrivial cartierDivTwoSpecInt.completeLinearSystem :=
  ⟨⟨⟨cartierDivTwoSpecInt, self_mem_completeLinearSystem
      (nonneg_iff_isEffective.mp cartierDivTwoSpecInt_pos.le)⟩,
    ⟨0, isEffective_zero, by rw [cartierDivTwoSpecInt_def]; simp⟩,
    fun h ↦ cartierDivTwoSpecInt_pos.ne' (congrArg Subtype.val h)⟩⟩

/-- Positive witness: $\mathrm{div}(2)$ on $\mathrm{Spec}\,\mathbb{Z}$ is base-point-free. -/
theorem isBasePointFree_cartierDivTwoSpecInt : cartierDivTwoSpecInt.IsBasePointFree := by
  rw [cartierDivTwoSpecInt_def]; exact isBasePointFree_principalCartierDivisor cartierUnitTwoSpecInt

end SpecIntWitnesses

section ProjectiveLineWitnesses

/-- Over every field $K$, the projective line $\mathbb{P}^1_K$ has at least two distinct points. -/
scoped instance instNontrivialProjectiveLine (K : Type u) [Field K] :
    Nontrivial (projectiveLine K) :=
  ⟨⟨projectiveLine.infinity K,
    (projectiveLine.polynomialChartι K 0).base (genericPoint _), fun h ↦
      projectiveLine.infinity_notMem_range_polynomialChartι K ⟨genericPoint _, h.symm⟩⟩⟩

/-- A Cartier divisor on $\mathbb{P}^1_K$ representing Serre's negative twisting bundle
$\mathcal{O}_{\mathbb{P}^1_K}(-1)$. -/
def negOneCartierDivProjectiveLine (K : Type u) [Field K] : CartierDivisor (projectiveLine K) :=
  (exists_nonempty_iso_sheaf
    (⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) (-1),
      inferInstance⟩ : InvertibleSheaf (projectiveLine K))).choose

/-- On $\mathbb{P}^1_K$, $\Gamma(\mathbb{P}^1_K, \mathcal{O}(D_{-1})) = \{0\}$ is a subsingleton. -/
theorem subsingleton_sections_negOneCartierDivProjectiveLine (K : Type u) [Field K] :
    Subsingleton Γ((negOneCartierDivProjectiveLine K).sheaf, ⊤) := by
  obtain ⟨e⟩ := (exists_nonempty_iso_sheaf
    (⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) (-1),
      inferInstance⟩ : InvertibleSheaf (projectiveLine K))).choose_spec
  refine Subsingleton.intro fun s₁ s₂ ↦ ?_
  have hzero (s : Γ((negOneCartierDivProjectiveLine K).sheaf, ⊤)) : s = 0 := by
    have h0 : e.inv.app ⊤ s = 0 :=
      TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg (by omega)
        (Pi.basisFun K (Fin 2)) (e.inv.app ⊤ s)
    have hcomp : e.hom.app ⊤ (e.inv.app ⊤ s) = s := congr($(e.inv_hom_id).app ⊤ s)
    exact hcomp.symm.trans ((congrArg (e.hom.app ⊤) h0).trans (map_zero _))
  exact (hzero s₁).trans (hzero s₂).symm

/-- On $\mathbb{P}^1_K$, the complete linear system of $D_{-1}$ is empty. -/
@[simp]
theorem completeLinearSystem_negOneCartierDivProjectiveLine (K : Type u) [Field K] :
    (negOneCartierDivProjectiveLine K).completeLinearSystem = ∅ :=
  (completeLinearSystem_eq_empty_iff _).mpr
    (subsingleton_sections_negOneCartierDivProjectiveLine K)

/-- On $\mathbb{P}^1_K$, the base locus of $D_{-1}$ is the entire projective line. -/
@[simp]
theorem baseLocus_negOneCartierDivProjectiveLine (K : Type u) [Field K] :
    (negOneCartierDivProjectiveLine K).baseLocus = Set.univ :=
  baseLocus_eq_univ_iff.mpr (subsingleton_sections_negOneCartierDivProjectiveLine K)

/-- Negative witness on $\mathbb{P}^1_K$: $D_{-1}$ is not base-point-free. -/
theorem not_isBasePointFree_negOneCartierDivProjectiveLine (K : Type u) [Field K] :
    ¬ (negOneCartierDivProjectiveLine K).IsBasePointFree := by
  simp [Set.univ_nonempty.ne_empty]

/-- On $\mathbb{P}^1_K$, the Cartier divisor $D_{-1}$ is nonzero. -/
theorem negOneCartierDivProjectiveLine_ne_zero (K : Type u) [Field K] :
    negOneCartierDivProjectiveLine K ≠ 0 := fun h0 ↦
  not_isBasePointFree_negOneCartierDivProjectiveLine K (h0 ▸ IsBasePointFree.zero)

/-- The group of Cartier divisors on $\mathbb{P}^1_K$ is nontrivial over every field $K$. -/
scoped instance instNontrivialCartierDivisorProjectiveLine (K : Type u) [Field K] :
    Nontrivial (CartierDivisor (projectiveLine K)) :=
  ⟨⟨negOneCartierDivProjectiveLine K, 0, negOneCartierDivProjectiveLine_ne_zero K⟩⟩

/-- Positive witness on $\mathbb{P}^1_{\mathbb{Q}}$: $\exists D$, $D$ is base-point-free. -/
theorem exists_isBasePointFree_projectiveLine_rat :
    ∃ D : CartierDivisor (projectiveLine ℚ), D.IsBasePointFree := ⟨0, IsBasePointFree.zero⟩

/-- Negative witness on $\mathbb{P}^1_{\mathbb{Q}}$: $\exists D$, $D$ is not base-point-free. -/
theorem exists_not_isBasePointFree_projectiveLine_rat :
    ∃ D : CartierDivisor (projectiveLine ℚ), ¬ D.IsBasePointFree :=
  ⟨negOneCartierDivProjectiveLine ℚ, not_isBasePointFree_negOneCartierDivProjectiveLine ℚ⟩

end ProjectiveLineWitnesses

end

end TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

end
