module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelEisenstein.SiegelFourierRank
public import PaperLib.RepresentationTheory.Lie.PrincipalSeries
public import PaperLib.RepresentationTheory.UnramifiedUnitaryDoublingEuler.CayleyDoublingEmbedding
public import PaperLib.RepresentationTheory.UnramifiedUnitaryDoublingEuler.InertSiegelIwasawa
public import PaperLib.RepresentationTheory.UnramifiedUnitaryDoublingEuler.SplitSiegelIwasawa
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.Five.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Normalized Spherical Siegel Sections and Explicit Cartan Evaluations

This module constructs the unique normalized spherical Siegel section $f_s^0 \in I_n(s,
\chi)^{K_{2n}}$ by bridging `PaperLib.UnitarySiegelEisenstein.SiegelSection` to
`Representation.normalizedSphericalVector` (`PaperLib.RepresentationTheory.Lie.PrincipalSeries`),
proves doubling bi-invariance under $K_n \times K_n$, and evaluates $f_s^0(\iota_n(g, 1))$
explicitly on Cartan elements at both split places ($E_v = F_v \times F_v$, general rank $n$) and
inert unramified places ($E/F$ unramified quadratic, $U(1, 1)$ in all residue characteristics
including $2$).
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open UnitarySimilitude PaperLib.UnitarySiegelEisenstein

namespace UnitaryDoubling

section GeneralSphericalSection

/-- Projection from the Siegel parabolic $P_S(E) \le \mathrm{U}(n, n)(E)$ to its Levi factor
$\mathrm{GL}_n(E)$ given by the upper-left $n \times n$ block. -/
def siegelParabolicLeviHom (n : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    siegelParabolic n E →* GL (Fin n) E where
  toFun p :=
    { val := p.1.1.val.toBlocks₁₁
      inv := (p⁻¹).1.1.val.toBlocks₁₁
      val_inv := by
        have hp21 : p.1.1.val.toBlocks₂₁ = 0 := mem_siegelParabolic_iff.mp p.2
        have hpinv21 : (p⁻¹).1.1.val.toBlocks₂₁ = 0 := mem_siegelParabolic_iff.mp (p⁻¹).2
        have hmul : p.1.1.val * (p⁻¹).1.1.val = 1 :=
          congrArg (fun x : siegelParabolic n E ↦ x.1.1.val) (mul_inv_cancel p)
        have hblk := congrArg Matrix.toBlocks₁₁ hmul
        rw [← fromBlocks_toBlocks p.1.1.val, ← fromBlocks_toBlocks (p⁻¹).1.1.val,
          hp21, hpinv21, fromBlocks_multiply, toBlocks_fromBlocks₁₁, Matrix.mul_zero, add_zero,
          ← fromBlocks_one, toBlocks_fromBlocks₁₁] at hblk
        exact hblk
      inv_val := by
        have hp21 : p.1.1.val.toBlocks₂₁ = 0 := mem_siegelParabolic_iff.mp p.2
        have hpinv21 : (p⁻¹).1.1.val.toBlocks₂₁ = 0 := mem_siegelParabolic_iff.mp (p⁻¹).2
        have hmul : (p⁻¹).1.1.val * p.1.1.val = 1 :=
          congrArg (fun x : siegelParabolic n E ↦ x.1.1.val) (inv_mul_cancel p)
        have hblk := congrArg Matrix.toBlocks₁₁ hmul
        rw [← fromBlocks_toBlocks p.1.1.val, ← fromBlocks_toBlocks (p⁻¹).1.1.val,
          hp21, hpinv21, fromBlocks_multiply, toBlocks_fromBlocks₁₁, Matrix.mul_zero, add_zero,
          ← fromBlocks_one, toBlocks_fromBlocks₁₁] at hblk
        exact hblk }
  map_one' := Units.ext <| by
    change ((1 : unitaryGroupNN n E).1.val).toBlocks₁₁ = 1
    rw [Subgroup.coe_one, Units.val_one, ← fromBlocks_one, toBlocks_fromBlocks₁₁]
  map_mul' p₁ p₂ := Units.ext <| by
    have hp₂21 : p₂.1.1.val.toBlocks₂₁ = 0 := mem_siegelParabolic_iff.mp p₂.2
    change (p₁.1.1.val * p₂.1.1.val).toBlocks₁₁ =
      p₁.1.1.val.toBlocks₁₁ * p₂.1.1.val.toBlocks₁₁
    conv_lhs =>
      rw [← fromBlocks_toBlocks p₁.1.1.val, ← fromBlocks_toBlocks p₂.1.1.val,
        hp₂21, fromBlocks_multiply, toBlocks_fromBlocks₁₁, Matrix.mul_zero, add_zero]

@[simp, grind =] theorem siegelParabolicLeviHom_coe {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (p : siegelParabolic n E) :
    (siegelParabolicLeviHom n E p).val = p.1.1.val.toBlocks₁₁ := by rfl

@[simp] theorem siegelParabolicLeviHom_siegelLeviHom {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (a : GL (Fin n) E) :
    siegelParabolicLeviHom n E ⟨siegelLeviHom n E a, siegelLeviHom_mem_siegelParabolic a⟩ = a :=
  Units.ext <| by rw [siegelParabolicLeviHom_coe, siegelLeviHom_coe, toBlocks_fromBlocks₁₁]

@[simp] theorem siegelParabolicLeviHom_siegelUnipotent {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (b : HermitianMat n E) :
    siegelParabolicLeviHom n E ⟨siegelUnipotent b, siegelUnipotent_mem_siegelParabolic b⟩ = 1 :=
  Units.ext <| by
    rw [siegelParabolicLeviHom_coe, siegelUnipotent_coe, toBlocks_fromBlocks₁₁, Units.val_one]

theorem eq_siegelUnipotent_mul_siegelLeviHom {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (p : siegelParabolic n E) :
    ∃ b : HermitianMat n E,
      (p : unitaryGroupNN n E) =
        siegelUnipotent b * siegelLeviHom n E (siegelParabolicLeviHom n E p) := by
  obtain ⟨⟨b, a⟩, hp, -⟩ := existsUnique_siegelParabolic_decomp p
  have ha : siegelParabolicLeviHom n E p = a := Units.ext <| by
    rw [siegelParabolicLeviHom_coe, hp, Subgroup.coe_mul, Units.val_mul,
      siegelUnipotent_coe, siegelLeviHom_coe, fromBlocks_multiply]
    simp [toBlocks_fromBlocks₁₁]
  exact ⟨b, by rw [ha, hp]⟩

/-- The unit-valued modulus character $p \mapsto |\nu(p)|^{s + n/2} \in \mathbb{C}^\times$
matching the parabolic normalization in `PaperLib.UnitarySiegelEisenstein.siegelFactor`. -/
noncomputable def siegelModulusChar {P : Type*} [Group P] (ν : P →* ℝˣ) (n : ℕ) (s : ℂ) :
    P →* ℂˣ where
  toFun p := Units.mk0 (((|(ν p : ℝ)| : ℝ) : ℂ) ^ (s + (n : ℂ) / 2)) (by
    have hpos : (0 : ℝ) < |(ν p : ℝ)| := abs_pos.mpr (Units.ne_zero _)
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne')))
  map_one' := Units.ext <| by simp
  map_mul' p₁ p₂ := Units.ext <| by
    simp only [Units.val_mk0, Units.val_mul, map_mul, abs_mul, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _) _

@[simp, grind =] theorem coe_siegelModulusChar_apply {P : Type*} [Group P] (ν : P →* ℝˣ)
    (n : ℕ) (s : ℂ) (p : P) :
    (siegelModulusChar ν n s p : ℂ) = (((|(ν p : ℝ)| : ℝ) : ℂ) ^ (s + (n : ℂ) / 2)) := by rfl

theorem siegelModulusChar_mul_char_eq_siegelFactor {G : Type*} [Group G] (P : Subgroup G)
    (χ : P →* ℂˣ) (ν : P →* ℝˣ) (n : ℕ) (s : ℂ) (p : P) :
    ((siegelModulusChar ν n s p * χ p : ℂˣ) : ℂ) = siegelFactor P χ ν n s p := by
  rw [Units.val_mul, coe_siegelModulusChar_apply, siegelFactor_def, mul_comm]

/-- Canonical $G$-equivariant linear isomorphism identifying
`PaperLib.UnitarySiegelEisenstein.SiegelSection` with `Representation.parabolicIndSubmodule`. -/
noncomputable def siegelSectionEquivParabolicInd (G : Type*) [Group G] (P : Subgroup G)
    (χ : P →* ℂˣ) (ν : P →* ℝˣ) (n : ℕ) (s : ℂ) :
    SiegelSection G P χ ν n s ≃ₗ[ℂ]
      Representation.parabolicIndSubmodule P (MonoidHom.id P) (siegelModulusChar ν n s)
        (Representation.charRep χ) where
  toFun f := ⟨f.1, (Representation.mem_parabolicIndSubmodule_iff).mpr fun p g ↦ by
    have h := (mem_siegelSection_iff G P χ ν n s).mp f.2 p g
    simpa [Representation.charRep_apply, Units.smul_def, smul_eq_mul,
      siegelFactor_def, coe_siegelModulusChar_apply, mul_assoc, mul_comm, mul_left_comm] using h⟩
  invFun f := ⟨f.1, (mem_siegelSection_iff G P χ ν n s).mpr fun p g ↦ by
    have h := (Representation.mem_parabolicIndSubmodule_iff).mp f.2 p g
    simpa [Representation.charRep_apply, Units.smul_def, smul_eq_mul,
      siegelFactor_def, coe_siegelModulusChar_apply, mul_assoc, mul_comm, mul_left_comm] using h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

@[simp] theorem coe_siegelSectionEquivParabolicInd_apply (G : Type*) [Group G] (P : Subgroup G)
    (χ : P →* ℂˣ) (ν : P →* ℝˣ) (n : ℕ) (s : ℂ) (f : SiegelSection G P χ ν n s) :
    ((siegelSectionEquivParabolicInd G P χ ν n s f).1 : G → ℂ) = f.1 := by
  rw [siegelSectionEquivParabolicInd]; rfl

@[simp] theorem coe_symm_siegelSectionEquivParabolicInd_apply (G : Type*) [Group G]
    (P : Subgroup G) (χ : P →* ℂˣ) (ν : P →* ℝˣ) (n : ℕ) (s : ℂ)
    (f : Representation.parabolicIndSubmodule P (MonoidHom.id P) (siegelModulusChar ν n s)
      (Representation.charRep χ)) :
    (((siegelSectionEquivParabolicInd G P χ ν n s).symm f).1 : G → ℂ) = f.1 := by
  rw [siegelSectionEquivParabolicInd]; rfl

/-- Canonical $G$-representation equivalence between `siegelPrincipalSeriesRep` and
`Representation.parabolicInd`. -/
noncomputable def siegelPrincipalSeriesEquivParabolicInd (G : Type*) [Group G] (P : Subgroup G)
    (χ : P →* ℂˣ) (ν : P →* ℝˣ) (n : ℕ) (s : ℂ) :
    (siegelPrincipalSeriesRep G P χ ν n s).Equiv
      (Representation.parabolicInd P (MonoidHom.id P) (siegelModulusChar ν n s)
        (Representation.charRep χ)) where
  toLinearEquiv := siegelSectionEquivParabolicInd G P χ ν n s
  isIntertwining' g := by
    ext f x
    change ((siegelSectionEquivParabolicInd G P χ ν n s
      (siegelPrincipalSeriesRep G P χ ν n s g f)).1 : G → ℂ) x =
      ((Representation.parabolicInd P (MonoidHom.id P) (siegelModulusChar ν n s)
        (Representation.charRep χ) g (siegelSectionEquivParabolicInd G P χ ν n s f)).1 : G → ℂ) x
    rw [coe_siegelSectionEquivParabolicInd_apply, siegelPrincipalSeriesRep_apply,
      Representation.coe_parabolicInd_apply, coe_siegelSectionEquivParabolicInd_apply]

@[simp] theorem siegelPrincipalSeriesEquivParabolicInd_toLinearEquiv (G : Type*) [Group G]
    (P : Subgroup G) (χ : P →* ℂˣ) (ν : P →* ℝˣ) (n : ℕ) (s : ℂ) :
    (siegelPrincipalSeriesEquivParabolicInd G P χ ν n s).toLinearEquiv =
      siegelSectionEquivParabolicInd G P χ ν n s := by rfl

@[simp] theorem coe_siegelPrincipalSeriesEquivParabolicInd_apply (G : Type*) [Group G]
    (P : Subgroup G) (χ : P →* ℂˣ) (ν : P →* ℝˣ) (n : ℕ) (s : ℂ)
    (f : SiegelSection G P χ ν n s) :
    ((siegelPrincipalSeriesEquivParabolicInd G P χ ν n s f).1 : G → ℂ) = f.1 := by rfl

@[simp] theorem coe_symm_siegelPrincipalSeriesEquivParabolicInd_apply (G : Type*) [Group G]
    (P : Subgroup G) (χ : P →* ℂˣ) (ν : P →* ℝˣ) (n : ℕ) (s : ℂ)
    (f : Representation.parabolicIndSubmodule P (MonoidHom.id P) (siegelModulusChar ν n s)
      (Representation.charRep χ)) :
    (((siegelPrincipalSeriesEquivParabolicInd G P χ ν n s).symm f).1 : G → ℂ) = f.1 := by rfl

/-- Dimension-one multiplicity-one for $K$-fixed Siegel sections under Iwasawa decomposition
$G = P \cdot K$ and triviality on $P \cap K$. -/
theorem finrank_siegelSection_invariants_eq_one (G : Type*) [Group G] (P K : Subgroup G)
    (hIwa : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) (χ : P →* ℂˣ) (ν : P →* ℝˣ)
    (n : ℕ) (s : ℂ) (hPK : ∀ p : P, (p : G) ∈ K → siegelFactor P χ ν n s p = 1) :
    Module.finrank ℂ
      (Representation.invariants ((siegelPrincipalSeriesRep G P χ ν n s).comp K.subtype)) = 1 := by
  have hUnram : ∀ m : (P ⊓ K : Subgroup G),
      siegelModulusChar ν n s (MonoidHom.id P ⟨m.1, m.2.1⟩) *
        χ (MonoidHom.id P ⟨m.1, m.2.1⟩) = 1 := fun m ↦ Units.ext <| by
    rw [MonoidHom.id_apply, siegelModulusChar_mul_char_eq_siegelFactor P χ ν n s ⟨m.1, m.2.1⟩,
      Units.val_one]
    exact hPK ⟨m.1, m.2.1⟩ m.2.2
  let e := siegelPrincipalSeriesEquivParabolicInd G P χ ν n s
  let eInv : Representation.invariants ((siegelPrincipalSeriesRep G P χ ν n s).comp K.subtype) ≃ₗ[ℂ]
      Representation.parabolicIndInvariantsK P (MonoidHom.id P) (siegelModulusChar ν n s)
        (Representation.charRep χ) K :=
    { toFun v := ⟨e v.1, Representation.mem_parabolicIndInvariantsK_iff.mpr fun k x ↦ by
        have hk := (Representation.mem_invariants _ v.1).mp v.2 k
        have h1 := congrArg (fun f ↦ (f.1 : G → ℂ) x) hk
        change ((siegelPrincipalSeriesRep G P χ ν n s (k : G) v.1 :
          SiegelSection G P χ ν n s) : G → ℂ) x = (v.1 : G → ℂ) x at h1
        rw [siegelPrincipalSeriesRep_apply] at h1
        dsimp [e, siegelPrincipalSeriesEquivParabolicInd]
        change ((siegelSectionEquivParabolicInd G P χ ν n s v.1).1 : G → ℂ) (x * k) =
          ((siegelSectionEquivParabolicInd G P χ ν n s v.1).1 : G → ℂ) x
        rw [coe_siegelSectionEquivParabolicInd_apply]
        exact h1⟩
      invFun w := ⟨e.symm w.1, (Representation.mem_invariants _ (e.symm w.1)).mpr fun k ↦ by
        apply Subtype.ext; ext x
        change ((siegelPrincipalSeriesRep G P χ ν n s (k : G) (e.symm w.1) :
          SiegelSection G P χ ν n s) : G → ℂ) x =
          ((e.symm w.1 : SiegelSection G P χ ν n s) : G → ℂ) x
        rw [siegelPrincipalSeriesRep_apply]
        dsimp [e, siegelPrincipalSeriesEquivParabolicInd]
        change (((siegelSectionEquivParabolicInd G P χ ν n s).symm w.1).1 : G → ℂ) (x * k) =
          (((siegelSectionEquivParabolicInd G P χ ν n s).symm w.1).1 : G → ℂ) x
        rw [coe_symm_siegelSectionEquivParabolicInd_apply]
        exact Representation.mem_parabolicIndInvariantsK_iff.mp w.2 k x⟩
      map_add' _ _ := Subtype.ext (map_add e _ _)
      map_smul' _ _ := Subtype.ext (map_smul e _ _)
      left_inv _ := Subtype.ext (e.toLinearEquiv.symm_apply_apply _)
      right_inv _ := Subtype.ext (e.toLinearEquiv.apply_symm_apply _) }
  have hpar := Representation.finrank_parabolicIndInvariantsK_eq_one (R := ℂ) P (MonoidHom.id P)
    (siegelModulusChar ν n s) χ K hIwa hUnram
  rw [eInv.finrank_eq, hpar]

/-- Uniqueness of $K$-spherical Siegel sections normalized at the identity. -/
theorem sphericalSiegelSection_unique {G : Type*} [Group G] (P K : Subgroup G)
    (hIwa : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) (χ : P →* ℂˣ) (ν : P →* ℝˣ)
    (n : ℕ) (s : ℂ) {f₁ f₂ : G → ℂ}
    (hf₁ : f₁ ∈ SiegelSection G P χ ν n s) (hf₂ : f₂ ∈ SiegelSection G P χ ν n s)
    (hk₁ : ∀ (g : G) (k : K), f₁ (g * k) = f₁ g)
    (hk₂ : ∀ (g : G) (k : K), f₂ (g * k) = f₂ g)
    (h1 : f₁ 1 = f₂ 1) :
    f₁ = f₂ := by
  ext g
  obtain ⟨p, hp, k, hk, rfl⟩ := hIwa g
  rw [hk₁ p ⟨k, hk⟩, hk₂ p ⟨k, hk⟩,
    ← mul_one p, (mem_siegelSection_iff G P χ ν n s).mp hf₁ ⟨p, hp⟩ 1,
    (mem_siegelSection_iff G P χ ν n s).mp hf₂ ⟨p, hp⟩ 1, h1]

/-- The unique normalized $K$-spherical Siegel section $f_s^0 \in I_n(s, \chi)^K$ with
$f_s^0(1) = 1$, constructed from `Representation.normalizedSphericalVector`. -/
noncomputable def sphericalSiegelSection (G : Type*) [Group G] (P K : Subgroup G)
    (hIwa : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) (χ : P →* ℂˣ) (ν : P →* ℝˣ)
    (n : ℕ) (s : ℂ) (hPK : ∀ p : P, (p : G) ∈ K → siegelFactor P χ ν n s p = 1) :
    G → ℂ :=
  ((Representation.normalizedSphericalVector P (MonoidHom.id P) (siegelModulusChar ν n s) χ K hIwa
    (fun m ↦ Units.ext <| by
      rw [MonoidHom.id_apply, siegelModulusChar_mul_char_eq_siegelFactor P χ ν n s ⟨m.1, m.2.1⟩,
        Units.val_one]
      exact hPK ⟨m.1, m.2.1⟩ m.2.2)).1 : G → ℂ)

theorem sphericalSiegelSection_def (G : Type*) [Group G] (P K : Subgroup G)
    (hIwa : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) (χ : P →* ℂˣ) (ν : P →* ℝˣ)
    (n : ℕ) (s : ℂ) (hPK : ∀ p : P, (p : G) ∈ K → siegelFactor P χ ν n s p = 1) :
    sphericalSiegelSection G P K hIwa χ ν n s hPK =
      ((Representation.normalizedSphericalVector P (MonoidHom.id P)
        (siegelModulusChar ν n s) χ K hIwa (fun m ↦ Units.ext <| by
          rw [MonoidHom.id_apply, siegelModulusChar_mul_char_eq_siegelFactor P χ ν n s
            ⟨m.1, m.2.1⟩, Units.val_one]
          exact hPK ⟨m.1, m.2.1⟩ m.2.2)).1 : G → ℂ) := by rfl

theorem sphericalSiegelSection_mem (G : Type*) [Group G] (P K : Subgroup G)
    (hIwa : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) (χ : P →* ℂˣ) (ν : P →* ℝˣ)
    (n : ℕ) (s : ℂ) (hPK : ∀ p : P, (p : G) ∈ K → siegelFactor P χ ν n s p = 1) :
    sphericalSiegelSection G P K hIwa χ ν n s hPK ∈ SiegelSection G P χ ν n s :=
  ((siegelSectionEquivParabolicInd G P χ ν n s).symm
    ((Representation.normalizedSphericalVector P (MonoidHom.id P)
      (siegelModulusChar ν n s) χ K hIwa _).1)).2

@[simp, grind =] theorem sphericalSiegelSection_one (G : Type*) [Group G] (P K : Subgroup G)
    (hIwa : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) (χ : P →* ℂˣ) (ν : P →* ℝˣ)
    (n : ℕ) (s : ℂ) (hPK : ∀ p : P, (p : G) ∈ K → siegelFactor P χ ν n s p = 1) :
    sphericalSiegelSection G P K hIwa χ ν n s hPK 1 = 1 :=
  Representation.normalizedSphericalVector_apply_one P (MonoidHom.id P)
    (siegelModulusChar ν n s) χ K hIwa _

theorem sphericalSiegelSection_mul_right (G : Type*) [Group G] (P K : Subgroup G)
    (hIwa : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) (χ : P →* ℂˣ) (ν : P →* ℝˣ)
    (n : ℕ) (s : ℂ) (hPK : ∀ p : P, (p : G) ∈ K → siegelFactor P χ ν n s p = 1)
    (g : G) (k : K) :
    sphericalSiegelSection G P K hIwa χ ν n s hPK (g * k) =
      sphericalSiegelSection G P K hIwa χ ν n s hPK g :=
  (Representation.mem_parabolicIndInvariantsK_iff.mp
    (Representation.normalizedSphericalVector P (MonoidHom.id P)
      (siegelModulusChar ν n s) χ K hIwa _).2) k g

@[simp, grind =] theorem sphericalSiegelSection_apply_mul (G : Type*) [Group G] (P K : Subgroup G)
    (hIwa : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) (χ : P →* ℂˣ) (ν : P →* ℝˣ)
    (n : ℕ) (s : ℂ) (hPK : ∀ p : P, (p : G) ∈ K → siegelFactor P χ ν n s p = 1)
    (p : P) (k : K) :
    sphericalSiegelSection G P K hIwa χ ν n s hPK ((p : G) * (k : G)) =
      siegelFactor P χ ν n s p := by
  have h := Representation.normalizedSphericalVector_apply_mul P (MonoidHom.id P)
    (siegelModulusChar ν n s) χ K hIwa
    (fun m ↦ Units.ext <| by
      rw [MonoidHom.id_apply, siegelModulusChar_mul_char_eq_siegelFactor P χ ν n s ⟨m.1, m.2.1⟩,
        Units.val_one]
      exact hPK ⟨m.1, m.2.1⟩ m.2.2) p k
  rwa [MonoidHom.id_apply, siegelModulusChar_mul_char_eq_siegelFactor P χ ν n s p] at h

/-- **Doubling bi-invariance**: for any $K_{2n}$-right-invariant Siegel section
$f \in I_n(s, \chi)$, the pullback $h \mapsto f(\iota_n(h, 1))$ is $K_n$-bi-invariant whenever
$\iota_n(K_n \times K_n) \le K_{2n}$ and `siegelFactor` equals `1` on $P_S \cap K_{2n}$. -/
theorem sphericalSiegelSection_doubling_biinvariant {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : GL (Fin n) E) (hH : H.valᴴ = -H.val) (δ : E) (hδ : δ + star δ = 1)
    (K_H : Subgroup (U H.val)) (K₂n : Subgroup (unitaryGroupNN n E))
    (hKH_mem : ∀ k₁ ∈ K_H, ∀ k₂ ∈ K_H, cayleyDoublingEmbed H hH δ hδ (k₁, k₂) ∈ K₂n)
    (χ : siegelParabolic n E →* ℂˣ) (ν : siegelParabolic n E →* ℝˣ) (s : ℂ)
    (hPK : ∀ p : siegelParabolic n E, (p : unitaryGroupNN n E) ∈ K₂n →
      siegelFactor (siegelParabolic n E) χ ν n s p = 1)
    {f : unitaryGroupNN n E → ℂ}
    (hf : f ∈ SiegelSection (unitaryGroupNN n E) (siegelParabolic n E) χ ν n s)
    (hfR : ∀ (g : unitaryGroupNN n E) (k : K₂n), f (g * k) = f g)
    {k₁ k₂ : U H.val} (hk₁ : k₁ ∈ K_H) (hk₂ : k₂ ∈ K_H) (h : U H.val) :
    f (cayleyDoublingEmbed H hH δ hδ (k₁ * h * k₂, 1)) =
      f (cayleyDoublingEmbed H hH δ hδ (h, 1)) := by
  have hdecomp : cayleyDoublingEmbed H hH δ hδ (k₁ * h * k₂, 1) =
      cayleyDoublingEmbed H hH δ hδ (k₁, k₁) * cayleyDoublingEmbed H hH δ hδ (h, 1) *
        cayleyDoublingEmbed H hH δ hδ (k₂, k₁⁻¹) := by
    rw [← map_mul, ← map_mul]
    simp [mul_assoc]
  have hp : cayleyDoublingEmbed H hH δ hδ (k₁, k₁) ∈ siegelParabolic n E :=
    cayleyDoublingEmbed_diag_mem_siegelParabolic H hH δ hδ k₁
  have hpk : cayleyDoublingEmbed H hH δ hδ (k₁, k₁) ∈ K₂n := hKH_mem k₁ hk₁ k₁ hk₁
  have hk_right : cayleyDoublingEmbed H hH δ hδ (k₂, k₁⁻¹) ∈ K₂n :=
    hKH_mem k₂ hk₂ k₁⁻¹ (K_H.inv_mem hk₁)
  rw [hdecomp, hfR _ ⟨_, hk_right⟩,
    (mem_siegelSection_iff (unitaryGroupNN n E) (siegelParabolic n E) χ ν n s).mp hf
      ⟨_, hp⟩ (cayleyDoublingEmbed H hH δ hδ (h, 1)),
    hPK ⟨_, hp⟩ hpk, one_mul]

end GeneralSphericalSection

section SplitCartanEvaluation

/-- Determinant of a `GL (Fin n) F` matrix as a `MonoidHom`. -/
private def glDetHom (n : ℕ) (F : Type*) [CommRing F] : GL (Fin n) F →* Fˣ where
  toFun g :=
    { val := g.val.det
      inv := (g⁻¹).val.det
      val_inv := by rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.det_one]
      inv_val := by rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.det_one] }
  map_one' := Units.ext Matrix.det_one
  map_mul' a b := Units.ext (Matrix.det_mul a.val b.val)

/-- Determinant of the first component of the Siegel Levi factor as a homomorphism
$P_S(F \times F) \to^\times F^\times$. -/
def splitLeviDetFstHom (n : ℕ) (F : Type*) [Field F] :
    siegelParabolic n (SwapProd F) →* Fˣ :=
  (glDetHom n F).comp
    ((GeneralLinearGroup.map (SwapProd.fstRingHom (R := F))).comp
      (siegelParabolicLeviHom n (SwapProd F)))

/-- Determinant of the second component of the Siegel Levi factor as a homomorphism
$P_S(F \times F) \to^\times F^\times$. -/
def splitLeviDetSndHom (n : ℕ) (F : Type*) [Field F] :
    siegelParabolic n (SwapProd F) →* Fˣ :=
  (glDetHom n F).comp
    ((GeneralLinearGroup.map (SwapProd.sndRingHom (R := F))).comp
      (siegelParabolicLeviHom n (SwapProd F)))

@[simp, grind =] theorem splitLeviDetFstHom_coe {n : ℕ} {F : Type*} [Field F]
    (p : siegelParabolic n (SwapProd F)) :
    (splitLeviDetFstHom n F p : F) = (siegelParabolicLeviHom n (SwapProd F) p).val.det.fst := by
  change (Matrix.map (siegelParabolicLeviHom n (SwapProd F) p).val
    (SwapProd.fstRingHom (R := F))).det = _
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, SwapProd.fstRingHom_apply]

@[simp, grind =] theorem splitLeviDetSndHom_coe {n : ℕ} {F : Type*} [Field F]
    (p : siegelParabolic n (SwapProd F)) :
    (splitLeviDetSndHom n F p : F) = (siegelParabolicLeviHom n (SwapProd F) p).val.det.snd := by
  change (Matrix.map (siegelParabolicLeviHom n (SwapProd F) p).val
    (SwapProd.sndRingHom (R := F))).det = _
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, SwapProd.sndRingHom_apply]

/-- Unramified Siegel induction character
$\chi(p) = \alpha_1^{v_F(\det a_1)} \alpha_2^{v_F(\det a_2)}$
at a split place $E_v = F_v \times F_v$. -/
noncomputable def splitSiegelChar (n : ℕ) (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (α₁ α₂ : ℂˣ) :
    siegelParabolic n (SwapProd F) →* ℂˣ where
  toFun p :=
    α₁ ^ Multiplicative.toAdd (TauCeti.normalizedValuation F (splitLeviDetFstHom n F p)) *
      α₂ ^ Multiplicative.toAdd (TauCeti.normalizedValuation F (splitLeviDetSndHom n F p))
  map_one' := by simp
  map_mul' p₁ p₂ := by
    simp only [map_mul, toAdd_mul, _root_.zpow_add]
    ac_rfl

/-- Split Siegel modulus character $p \mapsto |\det a_1|_F |\det a_2|_F \in \mathbb{R}^\times$. -/
noncomputable def splitSiegelModulus (n : ℕ) (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    siegelParabolic n (SwapProd F) →* ℝˣ where
  toFun p :=
    Units.mk0
      ((TauCeti.normalizedAbsoluteValue F (splitLeviDetFstHom n F p : F) : ℝ) *
        (TauCeti.normalizedAbsoluteValue F (splitLeviDetSndHom n F p : F) : ℝ))
      (mul_ne_zero
        (NNRat.cast_ne_zero.mpr (by
          rw [ne_eq, AbsoluteValue.eq_zero]
          exact Units.ne_zero (splitLeviDetFstHom n F p)))
        (NNRat.cast_ne_zero.mpr (by
          rw [ne_eq, AbsoluteValue.eq_zero]
          exact Units.ne_zero (splitLeviDetSndHom n F p))))
  map_one' := Units.ext <| by simp
  map_mul' p₁ p₂ := Units.ext <| by
    simp only [Units.val_mk0, Units.val_mul, map_mul, NNRat.cast_mul]
    ring

variable {n : ℕ} {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

@[simp, grind =] theorem splitSiegelChar_apply (α₁ α₂ : ℂˣ)
    (p : siegelParabolic n (SwapProd F)) :
    (splitSiegelChar n F α₁ α₂ p : ℂ) =
      (α₁ : ℂ) ^ Multiplicative.toAdd (TauCeti.normalizedValuation F (splitLeviDetFstHom n F p)) *
        (α₂ : ℂ) ^ Multiplicative.toAdd (TauCeti.normalizedValuation F (splitLeviDetSndHom n F p))
          := by
  dsimp [splitSiegelChar]
  simp [Units.val_zpow_eq_zpow_val]

@[simp, grind =] theorem coe_splitSiegelModulus_apply (p : siegelParabolic n (SwapProd F)) :
    (splitSiegelModulus n F p : ℝ) =
      (TauCeti.normalizedAbsoluteValue F (splitLeviDetFstHom n F p : F) : ℝ) *
        (TauCeti.normalizedAbsoluteValue F (splitLeviDetSndHom n F p : F) : ℝ) := by rfl

theorem abs_coe_splitSiegelModulus (p : siegelParabolic n (SwapProd F)) :
    |(splitSiegelModulus n F p : ℝ)| =
      (TauCeti.normalizedAbsoluteValue F (splitLeviDetFstHom n F p : F) : ℝ) *
        (TauCeti.normalizedAbsoluteValue F (splitLeviDetSndHom n F p : F) : ℝ) := by
  rw [coe_splitSiegelModulus_apply]
  exact abs_of_nonneg (mul_nonneg
    (NNRat.cast_nonneg (TauCeti.normalizedAbsoluteValue F (splitLeviDetFstHom n F p : F)))
    (NNRat.cast_nonneg (TauCeti.normalizedAbsoluteValue F (splitLeviDetSndHom n F p : F))))

/-- Triviality of `siegelFactor` on $P_S(F \times F) \cap K_{2n}$ at a split place. -/
theorem splitSiegelPK_trivial (α₁ α₂ : ℂˣ) (s : ℂ) (p : siegelParabolic n (SwapProd F))
    (hpK : (p : unitaryGroupNN n (SwapProd F)) ∈ splitSiegelCompact n F) :
    siegelFactor (siegelParabolic n (SwapProd F)) (splitSiegelChar n F α₁ α₂)
      (splitSiegelModulus n F) n s p = 1 := by
  obtain ⟨b, hb⟩ := eq_siegelUnipotent_mul_siegelLeviHom p
  have hone : (1 : unitaryGroupNN n (SwapProd F)) =
      siegelUnipotent (0 : HermitianMat n (SwapProd F)) * siegelLeviHom n _ 1 := by
    simp [siegelUnipotent_zero]
  let k₁ : splitSiegelCompact n F := 1
  let k₂ : splitSiegelCompact n F := ⟨(p : unitaryGroupNN n (SwapProd F)), hpK⟩
  have heq : (p : unitaryGroupNN n (SwapProd F)) * k₁ =
      (1 : siegelParabolic n (SwapProd F)) * k₂ := by
    simp [k₁, k₂]
  have hval := split_siegel_iwasawa_levi_det_valuation heq hb hone
  simp only [Units.val_one, Matrix.det_one, show (1 : SwapProd F).fst = 1 from rfl,
    show (1 : SwapProd F).snd = 1 from rfl, map_one] at hval
  have hv1 : TauCeti.normalizedValuation F (splitLeviDetFstHom n F p) = 1 := by
    rw [TauCeti.normalizedValuation_eq_one_iff, splitLeviDetFstHom_coe]
    exact hval.1
  have hv2 : TauCeti.normalizedValuation F (splitLeviDetSndHom n F p) = 1 := by
    rw [TauCeti.normalizedValuation_eq_one_iff, splitLeviDetSndHom_coe]
    exact hval.2
  have ha1 : (TauCeti.normalizedAbsoluteValue F (splitLeviDetFstHom n F p : F) : ℝ) = 1 := by
    rw [TauCeti.normalizedAbsoluteValue_coe, hv1, toAdd_one, neg_zero, zpow_zero, NNRat.cast_one]
  have ha2 : (TauCeti.normalizedAbsoluteValue F (splitLeviDetSndHom n F p : F) : ℝ) = 1 := by
    rw [TauCeti.normalizedAbsoluteValue_coe, hv2, toAdd_one, neg_zero, zpow_zero, NNRat.cast_one]
  simp only [siegelFactor_def, splitSiegelChar_apply, hv1, hv2, toAdd_one, zpow_zero, mul_one,
    abs_coe_splitSiegelModulus, ha1, ha2, Complex.ofReal_one, Complex.one_cpow]

/-- **Split Cartan evaluation of the normalized spherical Siegel section**:
for a uniformizer $\pi$ of $F$ and coweight $\lambda \in \mathbb{Z}^n$,
$$f_s^0(\iota_n(\mathrm{diag}(\pi^{\lambda}), 1)) =
  \prod_{i=1}^n \alpha_1^{\max(\lambda_i, 0)} \alpha_2^{\max(-\lambda_i, 0)}
    q_F^{-|\lambda_i|(s + n/2)}.$$ -/
theorem sphericalSiegelSection_split_cartanDiag (α₁ α₂ : ℂˣ) (s : ℂ)
    {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) (lam : Multiplicative (Fin n → ℤ)) :
    sphericalSiegelSection (unitaryGroupNN n (SwapProd F)) (siegelParabolic n (SwapProd F))
      (splitSiegelCompact n F) (exists_split_siegel_iwasawa)
      (splitSiegelChar n F α₁ α₂) (splitSiegelModulus n F) n s
      (splitSiegelPK_trivial α₁ α₂ s)
      (cayleyDoublingEmbed (splitUnitaryForm n F) (conjTranspose_splitUnitaryForm n F)
        (splitTraceOne F) (splitTraceOne_add_star F)
        ((splitUnitaryEquivGL n F).symm (Matrix.GeneralLinearGroup.cartanDiag π lam), 1)) =
      ∏ i : Fin n,
        (if 0 ≤ Multiplicative.toAdd lam i
          then (α₁ : ℂ) ^ (Multiplicative.toAdd lam i)
          else (α₂ : ℂ) ^ (-(Multiplicative.toAdd lam i))) *
        ((Nat.card 𝓀[F] : ℂ) ^
          (-((|Multiplicative.toAdd lam i| : ℤ) : ℂ) * (s + (n : ℂ) / 2))) := by
  let g₁ := Matrix.GeneralLinearGroup.cartanDiag π lam
  let g : U (splitUnitaryForm n F).val := (splitUnitaryEquivGL n F).symm g₁
  let e : Fin n → ℤ := fun i ↦ Multiplicative.toAdd lam i
  have hπ_int : (π : F) ∈ 𝒪[F] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd]
    omega
  have hπ_zpow_int : ∀ m : ℤ, 0 ≤ m → (π : F) ^ m ∈ 𝒪[F] := fun m hm ↦ by
    lift m to ℕ using hm
    rw [zpow_natCast]
    exact (𝒪[F]).pow_mem hπ_int m
  let A_diag : Fin n → F := fun i ↦ if 0 ≤ e i then (π : F) ^ e i else 1
  let A_inv_diag : Fin n → F := fun i ↦ if 0 ≤ e i then (π : F) ^ (-e i) else 1
  let B_diag : Fin n → F := fun i ↦ if 0 ≤ e i then 1 else 0
  let D_diag : Fin n → F := fun i ↦ if 0 ≤ e i then 1 else (π : F) ^ e i
  let D_inv_diag : Fin n → F := fun i ↦ if 0 ≤ e i then 1 else (π : F) ^ (-e i)
  let K₁₂_diag : Fin n → F := fun i ↦ if 0 ≤ e i then -1 else 0
  let K₂₁_diag : Fin n → F := fun i ↦ if 0 ≤ e i then 1 - (π : F) ^ e i else (π : F) ^ (-e i) - 1
  let K₂₂_diag : Fin n → F := fun i ↦ if 0 ≤ e i then (π : F) ^ e i else 1
  let L₁₁_diag : Fin n → F := fun i ↦ if 0 ≤ e i then (π : F) ^ e i else 1
  let L₁₂_diag : Fin n → F := fun i ↦ if 0 ≤ e i then 1 else 0
  let L₂₁_diag : Fin n → F := fun i ↦ if 0 ≤ e i then (π : F) ^ e i - 1 else 1 - (π : F) ^ (-e i)
  let L₂₂_diag : Fin n → F := fun _ ↦ 1
  have hAD_mul : ∀ f₁ f₂ : Fin n → F, (∀ i, f₁ i * f₂ i = 1) →
      Matrix.diagonal f₁ * Matrix.diagonal f₂ = 1 := fun f₁ f₂ h ↦ by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact h i
    · rfl
  have hA : Matrix.diagonal A_diag * Matrix.diagonal A_inv_diag = 1 :=
    hAD_mul A_diag A_inv_diag fun i ↦ by
      dsimp [A_diag, A_inv_diag]; split_ifs
      · rw [← zpow_add₀ (Units.ne_zero _), add_neg_cancel, zpow_zero]
      · exact mul_one _
  have hD : Matrix.diagonal D_diag * Matrix.diagonal D_inv_diag = 1 :=
    hAD_mul D_diag D_inv_diag fun i ↦ by
      dsimp [D_diag, D_inv_diag]; split_ifs
      · exact mul_one _
      · rw [← zpow_add₀ (Units.ne_zero _), add_neg_cancel, zpow_zero]
  have hA' : Matrix.diagonal A_inv_diag * Matrix.diagonal A_diag = 1 :=
    hAD_mul A_inv_diag A_diag fun i ↦ by
      dsimp [A_diag, A_inv_diag]; split_ifs
      · rw [← zpow_add₀ (Units.ne_zero _), neg_add_cancel, zpow_zero]
      · exact mul_one _
  have hD' : Matrix.diagonal D_inv_diag * Matrix.diagonal D_diag = 1 :=
    hAD_mul D_inv_diag D_diag fun i ↦ by
      dsimp [D_diag, D_inv_diag]; split_ifs
      · exact mul_one _
      · rw [← zpow_add₀ (Units.ne_zero _), neg_add_cancel, zpow_zero]
  let p₁ : GL (Fin n ⊕ Fin n) F :=
    { val := Matrix.fromBlocks (Matrix.diagonal A_diag) (Matrix.diagonal B_diag) 0
        (Matrix.diagonal D_diag)
      inv := Matrix.fromBlocks (Matrix.diagonal A_inv_diag)
        (-(Matrix.diagonal A_inv_diag * Matrix.diagonal B_diag * Matrix.diagonal D_inv_diag))
        0 (Matrix.diagonal D_inv_diag)
      val_inv := by
        rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, hA, hD, Matrix.mul_neg,
          neg_zero, zero_add, ← Matrix.mul_assoc, Matrix.one_mul, neg_add_cancel, and_self]
      inv_val := by
        rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hA', hD', Matrix.neg_mul,
          Matrix.mul_assoc, Matrix.mul_one, add_neg_cancel, and_self] }
  let k₁ : GL (Fin n ⊕ Fin n) F :=
    { val := Matrix.fromBlocks 1 (Matrix.diagonal K₁₂_diag) (Matrix.diagonal K₂₁_diag)
        (Matrix.diagonal K₂₂_diag)
      inv := Matrix.fromBlocks (Matrix.diagonal L₁₁_diag) (Matrix.diagonal L₁₂_diag)
        (Matrix.diagonal L₂₁_diag) (Matrix.diagonal L₂₂_diag)
      val_inv := by
        rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
        simp only [Matrix.one_mul, Matrix.diagonal_mul_diagonal]
        refine ⟨?_, ?_, ?_, ?_⟩
        · ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with hij
          · subst hij; dsimp [L₁₁_diag, K₁₂_diag, L₂₁_diag]; split_ifs <;> ring
          · simp
        · ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.zero_apply]
          split_ifs with hij
          · subst hij; dsimp [L₁₂_diag, K₁₂_diag, L₂₂_diag]; split_ifs <;> ring
          · simp
        · ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.zero_apply]
          split_ifs with hij
          · subst hij; dsimp [K₂₁_diag, L₁₁_diag, K₂₂_diag, L₂₁_diag]; split_ifs <;> ring
          · simp
        · ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with hij
          · subst hij; dsimp [K₂₁_diag, L₁₂_diag, K₂₂_diag, L₂₂_diag]; split_ifs <;> ring
          · simp
      inv_val := by
        rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
        simp only [Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        refine ⟨?_, ?_, ?_, ?_⟩
        · ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with hij
          · subst hij; dsimp [L₁₁_diag, L₁₂_diag, K₂₁_diag]; split_ifs <;> ring
          · simp
        · ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.zero_apply]
          split_ifs with hij
          · subst hij; dsimp [L₁₁_diag, K₁₂_diag, L₁₂_diag, K₂₂_diag]; split_ifs <;> ring
          · simp
        · ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.zero_apply]
          split_ifs with hij
          · subst hij; dsimp [L₂₁_diag, L₂₂_diag, K₂₁_diag]; split_ifs <;> ring
          · simp
        · ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with hij
          · subst hij; dsimp [L₂₁_diag, K₁₂_diag, L₂₂_diag, K₂₂_diag]; split_ifs <;> ring
          · simp }
  have hp_mem : (unitaryGroupNNSwapProdEquiv n F).symm p₁ ∈ siegelParabolic n (SwapProd F) :=
    symm_unitaryGroupNNSwapProdEquiv_mem_siegelParabolic_of_toBlocks₂₁ p₁ (by simp [p₁])
  have hk_int : k₁ ∈ GeneralLinearGroup.integralSubgroup (Fin n ⊕ Fin n) 𝒪[F] := by
    have hdiag_mem : ∀ d : Fin n → F, (∀ i, d i ∈ 𝒪[F]) →
        ∀ i j, Matrix.diagonal d i j ∈ 𝒪[F] := fun d hd i j ↦ by
      rw [Matrix.diagonal_apply]; split_ifs <;> [exact hd i; exact (𝒪[F]).zero_mem]
    have h1 : ∀ i j : Fin n, (1 : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := fun i j ↦ by
      rw [Matrix.one_apply]; split_ifs <;> [exact (𝒪[F]).one_mem; exact (𝒪[F]).zero_mem]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rcases i with i | i <;> rcases j with j | j
      · exact h1 i j
      · exact hdiag_mem K₁₂_diag (fun l ↦ by
          dsimp [K₁₂_diag]; split_ifs <;> [exact neg_mem (𝒪[F]).one_mem; exact (𝒪[F]).zero_mem]) i j
      · exact hdiag_mem K₂₁_diag (fun l ↦ by
          dsimp [K₂₁_diag]; split_ifs with hl
          · exact sub_mem (𝒪[F]).one_mem (hπ_zpow_int _ hl)
          · exact sub_mem (hπ_zpow_int _ (by omega)) (𝒪[F]).one_mem) i j
      · exact hdiag_mem K₂₂_diag (fun l ↦ by
          dsimp [K₂₂_diag]; split_ifs with hl
          · exact hπ_zpow_int _ hl
          · exact (𝒪[F]).one_mem) i j
    · rcases i with i | i <;> rcases j with j | j
      · exact hdiag_mem L₁₁_diag (fun l ↦ by
          dsimp [L₁₁_diag]; split_ifs with hl
          · exact hπ_zpow_int _ hl
          · exact (𝒪[F]).one_mem) i j
      · exact hdiag_mem L₁₂_diag (fun l ↦ by
          dsimp [L₁₂_diag]; split_ifs <;> [exact (𝒪[F]).one_mem; exact (𝒪[F]).zero_mem]) i j
      · exact hdiag_mem L₂₁_diag (fun l ↦ by
          dsimp [L₂₁_diag]; split_ifs with hl
          · exact sub_mem (hπ_zpow_int _ hl) (𝒪[F]).one_mem
          · exact sub_mem (𝒪[F]).one_mem (hπ_zpow_int _ (by omega))) i j
      · exact h1 i j
  have hk_mem : (unitaryGroupNNSwapProdEquiv n F).symm k₁ ∈ splitSiegelCompact n F :=
    (unitaryGroupNNSwapProdEquiv_mem_integral_iff _).mpr (by simpa using hk_int)
  have hprod : cayleyDoublingEmbed (splitUnitaryForm n F) (conjTranspose_splitUnitaryForm n F)
      (splitTraceOne F) (splitTraceOne_add_star F) (g, 1) =
      (unitaryGroupNNSwapProdEquiv n F).symm p₁ * (unitaryGroupNNSwapProdEquiv n F).symm k₁ := by
    apply (unitaryGroupNNSwapProdEquiv n F).injective
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    apply Units.ext
    have hlhs : (unitaryGroupNNSwapProdEquiv n F (cayleyDoublingEmbed (splitUnitaryForm n F)
        (conjTranspose_splitUnitaryForm n F) (splitTraceOne F) (splitTraceOne_add_star F)
        (g, 1))).val =
        Matrix.fromBlocks 1 0 (1 - g₁.val) g₁.val := by
      rw [unitaryGroupNNSwapProdEquiv_apply]
      change (cayleyDoublingEmbed (splitUnitaryForm n F) (conjTranspose_splitUnitaryForm n F)
        (splitTraceOne F) (splitTraceOne_add_star F) (g, 1)).1.val.map
        (SwapProd.fstRingHom (R := F)) = _
      rw [cayleyDoublingEmbed_coe, coe_cayleyDoublingGL_inv, cayleyDoublingMatrix_def,
        Matrix.map_mul, Matrix.map_mul]
      have hHinv_eq : ((splitUnitaryForm n F)⁻¹).val = (splitUnitaryForm n F).val := by
        have hmul : splitUnitaryForm n F * splitUnitaryForm n F = 1 := Units.ext (by
          rw [Units.val_mul, Units.val_one, coe_splitUnitaryForm, SwapProd.skewForm_def,
            Matrix.transpose_one, SwapProd.pairMatrix_mul, mul_one, neg_mul, mul_neg, neg_neg,
            one_mul, SwapProd.pairMatrix_one])
        exact congrArg Units.val (inv_eq_of_mul_eq_one_right hmul)
      have hfst0 : (0 : SwapProd F).fst = 0 := by rw [← SwapProd.fstRingHom_apply, map_zero]
      have hfst1 : (1 : SwapProd F).fst = 1 := by rw [← SwapProd.fstRingHom_apply, map_one]
      have hSinv_fst : (Matrix.fromBlocks
          (star (splitTraceOne F) • (1 : Matrix (Fin n) (Fin n) (SwapProd F)))
          (-(splitTraceOne F • 1)) (-((splitUnitaryForm n F)⁻¹).val)
          (-((splitUnitaryForm n F)⁻¹).val)).map (SwapProd.fstRingHom (R := F)) =
          Matrix.fromBlocks 0 (-1) (-1) (-1) := by
        rw [hHinv_eq]
        ext i j; rcases i with i | i <;> rcases j with j | j
        · by_cases hij : i = j <;> simp [hij, fromBlocks_apply₁₁,
            SwapProd.fstRingHom_apply, SwapProd.fst_star, snd_splitTraceOne, hfst0]
        · by_cases hij : i = j <;> simp [hij, fromBlocks_apply₁₂,
            SwapProd.fstRingHom_apply, fst_splitTraceOne, hfst0, map_neg]
        · by_cases hij : i = j <;> simp [hij, fromBlocks_apply₂₁, coe_splitUnitaryForm,
            SwapProd.skewForm_def, SwapProd.fst_pairMatrix, SwapProd.fstRingHom_apply,
            map_neg]
        · by_cases hij : i = j <;> simp [hij, fromBlocks_apply₂₂, coe_splitUnitaryForm,
            SwapProd.skewForm_def, SwapProd.fst_pairMatrix, SwapProd.fstRingHom_apply,
            map_neg]
      have hS_fst : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) (SwapProd F))
          (-(splitTraceOne F • (splitUnitaryForm n F).val)) (-1)
          (-(star (splitTraceOne F) • (splitUnitaryForm n F).val))).map
          (SwapProd.fstRingHom (R := F)) =
          Matrix.fromBlocks 1 (-1) (-1) 0 := by
        ext i j; rcases i with i | i <;> rcases j with j | j
        · by_cases hij : i = j <;> simp [hij, fromBlocks_apply₁₁,
            SwapProd.fstRingHom_apply, hfst1, hfst0]
        · by_cases hij : i = j <;> simp [hij, fromBlocks_apply₁₂, coe_splitUnitaryForm,
            SwapProd.skewForm_def, SwapProd.fst_pairMatrix, SwapProd.fstRingHom_apply,
            fst_splitTraceOne, map_neg, map_mul]
        · by_cases hij : i = j <;> simp [hij, fromBlocks_apply₂₁,
            SwapProd.fstRingHom_apply, hfst1, hfst0, map_neg]
        · by_cases hij : i = j <;> simp [hij, fromBlocks_apply₂₂,
            SwapProd.fstRingHom_apply, SwapProd.fst_star, snd_splitTraceOne, map_neg, map_mul]
      have hg_fst : (Matrix.fromBlocks g.1.val 0 0
          (1 : U (splitUnitaryForm n F).val).1.val).map
          (SwapProd.fstRingHom (R := F)) = Matrix.fromBlocks g₁.val 0 0 1 := by
        have hg1 : g.1.val.map (SwapProd.fstRingHom (R := F)) = g₁.val := by
          simp [g, splitUnitaryEquivGL_symm_coe, SwapProd.coe_pairGL,
            SwapProd.map_fstRingHom_pairMatrix]
        ext i j; rcases i with i | i <;> rcases j with j | j
        · exact congrFun (congrFun hg1 i) j
        · simp [fromBlocks_apply₁₂, SwapProd.fstRingHom_apply, hfst0]
        · simp [fromBlocks_apply₂₁, SwapProd.fstRingHom_apply, hfst0]
        · by_cases hij : i = j <;> simp [hij, fromBlocks_apply₂₂,
            SwapProd.fstRingHom_apply, hfst1, hfst0]
      dsimp only
      rw [hSinv_fst, hg_fst, hS_fst, fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero, sub_eq_add_neg,
        add_comm]
    rw [hlhs, Units.val_mul]
    change Matrix.fromBlocks 1 0 (1 - g₁.val) g₁.val = p₁.val * k₁.val
    rw [fromBlocks_multiply, fromBlocks_inj]
    simp only [Matrix.mul_one, Matrix.zero_mul, zero_add, Matrix.diagonal_mul_diagonal]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; simp only [Matrix.one_apply, Matrix.add_apply, Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij; dsimp [A_diag, B_diag, K₂₁_diag]; split_ifs <;> ring
      · simp
    · ext i j; simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij; dsimp [A_diag, K₁₂_diag, B_diag, K₂₂_diag]; split_ifs <;> ring
      · simp
    · ext i j; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, g₁,
        Matrix.GeneralLinearGroup.coe_cartanDiag]
      split_ifs with hij
      · subst hij; dsimp [D_diag, K₂₁_diag, e]
        split_ifs
        · ring
        · rw [mul_sub, mul_one, ← zpow_add₀ (Units.ne_zero _), add_neg_cancel, zpow_zero]
      · simp
    · ext i j; simp only [Matrix.diagonal_apply, g₁, Matrix.GeneralLinearGroup.coe_cartanDiag]
      split_ifs with hij
      · subst hij; dsimp [D_diag, K₂₂_diag, e]; split_ifs <;> ring
      · rfl
  rw [hprod, @sphericalSiegelSection_apply_mul _ _ _ _ _ _ _ _ _ _ ⟨_, hp_mem⟩ ⟨_, hk_mem⟩,
    siegelFactor_def]
  let p := (⟨(unitaryGroupNNSwapProdEquiv n F).symm p₁, hp_mem⟩ :
    siegelParabolic n (SwapProd F))
  have hp_fst_eq : (siegelParabolicLeviHom n (SwapProd F) p).val.map
      (SwapProd.fstRingHom (R := F)) = Matrix.diagonal A_diag := by
    ext i j
    simp [p, siegelParabolicLeviHom_coe, toBlocks₁₁, p₁, SwapProd.fstRingHom_apply]
  have hp_d22_eq : (p.1.1.val.toBlocks₂₂).map (SwapProd.fstRingHom (R := F)) =
      Matrix.diagonal D_diag := by
    ext i j
    simp [p, toBlocks₂₂, p₁, SwapProd.fstRingHom_apply]
  have hdet1 : (splitLeviDetFstHom n F p : F) = ∏ i : Fin n, A_diag i := by
    rw [splitLeviDetFstHom_coe, ← SwapProd.fstRingHom_apply, RingHom.map_det,
      RingHom.mapMatrix_apply, hp_fst_eq, Matrix.det_diagonal]
  have hdet2 : (splitLeviDetSndHom n F p : F) = (∏ i : Fin n, D_diag i)⁻¹ := by
    obtain ⟨b, hb⟩ := eq_siegelUnipotent_mul_siegelLeviHom p
    set a := siegelParabolicLeviHom n (SwapProd F) p
    have h22 : p.1.1.val.toBlocks₂₂ = ((a⁻¹).val)ᴴ := by
      rw [hb, Subgroup.coe_mul, Units.val_mul, siegelUnipotent_coe, siegelLeviHom_coe,
        fromBlocks_multiply, toBlocks_fromBlocks₂₂, Matrix.zero_mul, zero_add, Matrix.one_mul]
    have h22_fst : (p.1.1.val.toBlocks₂₂).map (SwapProd.fstRingHom (R := F)) =
        (((a⁻¹).val).map (SwapProd.sndRingHom (R := F)))ᵀ := by
      rw [h22]; ext i j
      simp [Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
        SwapProd.fstRingHom_apply, SwapProd.sndRingHom_apply, SwapProd.fst_star]
    rw [h22_fst] at hp_d22_eq
    have hdet_inv : (a⁻¹).val.det.snd = ∏ i : Fin n, D_diag i := by
      have h := congrArg Matrix.det hp_d22_eq
      rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
        SwapProd.sndRingHom_apply, Matrix.det_diagonal] at h
      exact h
    have hmul : a.val.det.snd * (a⁻¹).val.det.snd = 1 :=
      congrArg SwapProd.snd (show a.val.det * (a⁻¹).val.det = 1 by
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one])
    rw [hdet_inv] at hmul
    rw [splitLeviDetSndHom_coe]
    exact eq_inv_of_mul_eq_one_left hmul
  have hdet2_prod : (splitLeviDetSndHom n F p : F) = ∏ i : Fin n, D_inv_diag i := by
    rw [hdet2, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [D_diag, D_inv_diag]; split_ifs <;> [exact inv_one; exact (_root_.zpow_neg _ _).symm]
  have hdet1_unit : splitLeviDetFstHom n F p =
      ∏ i : Fin n, if 0 ≤ e i then π ^ e i else 1 := Units.ext <| by
    rw [hdet1]
    change _ = (Units.coeHom F) (∏ i : Fin n, if 0 ≤ e i then π ^ e i else 1)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [A_diag]; split_ifs <;> simp
  have hdet2_unit : splitLeviDetSndHom n F p =
      ∏ i : Fin n, if 0 ≤ e i then 1 else π ^ (-e i) := Units.ext <| by
    rw [hdet2_prod]
    change _ = (Units.coeHom F) (∏ i : Fin n, if 0 ≤ e i then 1 else π ^ (-e i))
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [D_inv_diag]; split_ifs <;> simp
  have hnv1 : Multiplicative.toAdd (TauCeti.normalizedValuation F (splitLeviDetFstHom n F p)) =
      ∑ i : Fin n, if 0 ≤ e i then e i else 0 := by
    rw [hdet1_unit, map_prod, toAdd_prod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def π).mp hπ),
        toAdd_ofAdd]
    · simp
  have hnv2 : Multiplicative.toAdd (TauCeti.normalizedValuation F (splitLeviDetSndHom n F p)) =
      ∑ i : Fin n, if 0 ≤ e i then 0 else -e i := by
    rw [hdet2_unit, map_prod, toAdd_prod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · simp
    · rw [TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def π).mp hπ),
        toAdd_ofAdd]
  have hzpow_sum : ∀ (z : ℂˣ) (t : Finset (Fin n)) (f : Fin n → ℤ),
      (z : ℂ) ^ (∑ i ∈ t, f i) = ∏ i ∈ t, (z : ℂ) ^ f i := fun z t f ↦ by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.sum_cons, Finset.prod_cons, zpow_add₀ (Units.ne_zero z), ih]
  have hχ : (splitSiegelChar n F α₁ α₂ p : ℂ) =
      ∏ i : Fin n, if 0 ≤ e i then (α₁ : ℂ) ^ (e i) else (α₂ : ℂ) ^ (-e i) := by
    rw [splitSiegelChar_apply, hnv1, hnv2, hzpow_sum, hzpow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hq_pos : (0 : ℝ) < Nat.card 𝓀[F] := by exact_mod_cast Nat.card_pos (α := 𝓀[F])
  have hν : ((abs (splitSiegelModulus n F p : ℝ) : ℝ) : ℂ) ^ (s + (n : ℂ) / 2) =
      ∏ i : Fin n, (Nat.card 𝓀[F] : ℂ) ^ (-((abs (e i) : ℤ) : ℂ) * (s + (n : ℂ) / 2)) := by
    have h1 : (TauCeti.normalizedAbsoluteValue F (splitLeviDetFstHom n F p : F) : ℝ) *
        (TauCeti.normalizedAbsoluteValue F (splitLeviDetSndHom n F p : F) : ℝ) =
        (Nat.card 𝓀[F] : ℝ) ^ (-(∑ i : Fin n, |e i|)) := by
      rw [TauCeti.normalizedAbsoluteValue_coe, TauCeti.normalizedAbsoluteValue_coe,
        hnv1, hnv2]
      push_cast
      rw [← zpow_add₀ hq_pos.ne']
      congr 1
      rw [← neg_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · rw [add_zero, abs_of_nonneg h]
      · rw [zero_add, abs_of_neg (lt_of_not_ge h)]
    rw [abs_coe_splitSiegelModulus, h1]
    have hreal : ∀ (t : Finset (Fin n)), (Nat.card 𝓀[F] : ℝ) ^ (-(∑ i ∈ t, |e i|)) =
        ∏ i ∈ t, (Nat.card 𝓀[F] : ℝ) ^ (-|e i|) := fun t ↦ by
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t' _ ih =>
        rw [Finset.sum_cons, neg_add, zpow_add₀ hq_pos.ne', Finset.prod_cons, ih]
    have hnonneg : ∀ i : Fin n, (0 : ℝ) ≤ (Nat.card 𝓀[F] : ℝ) ^ (-|e i|) := fun _ ↦
      zpow_nonneg hq_pos.le _
    have hprod_nonneg : ∀ (t : Finset (Fin n)), (0 : ℝ) ≤ ∏ i ∈ t, (Nat.card 𝓀[F] : ℝ) ^ (-|e i|) :=
      fun t ↦ Finset.prod_nonneg fun _ _ ↦ hnonneg _
    have hq_arg : (((Nat.card 𝓀[F] : ℝ) : ℂ)).arg = 0 :=
      Complex.arg_ofReal_of_nonneg hq_pos.le
    have hprod_cpow : ∀ (t : Finset (Fin n)),
        (((∏ i ∈ t, (Nat.card 𝓀[F] : ℝ) ^ (-|e i|) : ℝ) : ℂ)) ^ (s + (n : ℂ) / 2) =
        ∏ i ∈ t, (Nat.card 𝓀[F] : ℂ) ^ (-((abs (e i) : ℤ) : ℂ) * (s + (n : ℂ) / 2)) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t' _ ih =>
        have hpow_mul : ((((Nat.card 𝓀[F] : ℝ) : ℂ) ^ (-|e a|))) ^ (s + (n : ℂ) / 2) =
            (((Nat.card 𝓀[F] : ℝ) : ℂ)) ^ (((-|e a| : ℤ) : ℂ) * (s + (n : ℂ) / 2)) :=
          (Complex.cpow_int_mul'
            (by rw [hq_arg, mul_zero]; exact neg_lt_zero.mpr Real.pi_pos)
            (by rw [hq_arg, mul_zero]; exact Real.pi_pos.le) _).symm
        rw [Finset.prod_cons, Finset.prod_cons, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg (hnonneg a) (hprod_nonneg t'), ih,
          Complex.ofReal_zpow, hpow_mul]
        simp [Int.cast_neg]
    have hreal' : (Nat.card 𝓀[F] : ℝ) ^ (-(∑ i : Fin n, |e i|)) =
        ∏ i : Fin n, (Nat.card 𝓀[F] : ℝ) ^ (-|e i|) := hreal Finset.univ
    have hprod_cpow' :
        (((∏ i : Fin n, (Nat.card 𝓀[F] : ℝ) ^ (-|e i|) : ℝ) : ℂ)) ^ (s + (n : ℂ) / 2) =
        ∏ i : Fin n, (Nat.card 𝓀[F] : ℂ) ^ (-((abs (e i) : ℤ) : ℂ) * (s + (n : ℂ) / 2)) :=
      hprod_cpow Finset.univ
    rw [hreal', hprod_cpow']
  rw [hχ, hν, ← Finset.prod_mul_distrib]

end SplitCartanEvaluation

section InertCartanEvaluation

/-- Determinant of the Siegel Levi factor as a homomorphism $P_S(E) \to^\times E^\times$. -/
def inertLeviDetHom (n : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    siegelParabolic n E →* Eˣ :=
  (glDetHom n E).comp (siegelParabolicLeviHom n E)

@[simp, grind =] theorem inertLeviDetHom_coe {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (p : siegelParabolic n E) :
    (inertLeviDetHom n E p : E) = (siegelParabolicLeviHom n E p).val.det := by rfl

/-- Unramified Siegel induction character $p \mapsto \chi_0^{v_E(\det a)}$ at an inert place. -/
noncomputable def inertSiegelChar (n : ℕ) (E : Type*) [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [StarRing E] (χ₀ : ℂˣ) :
    siegelParabolic n E →* ℂˣ where
  toFun p := χ₀ ^ Multiplicative.toAdd (TauCeti.normalizedValuation E (inertLeviDetHom n E p))
  map_one' := by simp
  map_mul' p₁ p₂ := by simp only [map_mul, toAdd_mul, _root_.zpow_add]

@[simp, grind =] theorem inertSiegelChar_apply {n : ℕ} {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [StarRing E] (χ₀ : ℂˣ)
    (p : siegelParabolic n E) :
    (inertSiegelChar n E χ₀ p : ℂ) =
      (χ₀ : ℂ) ^ Multiplicative.toAdd (TauCeti.normalizedValuation E (inertLeviDetHom n E p)) := by
  unfold inertSiegelChar
  simp [Units.val_zpow_eq_zpow_val]

/-- Inert Siegel modulus character $p \mapsto |\det a|_E \in \mathbb{R}^\times$. -/
noncomputable def inertSiegelModulus (n : ℕ) (E : Type*) [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [StarRing E] :
    siegelParabolic n E →* ℝˣ where
  toFun p :=
    Units.mk0 (TauCeti.normalizedAbsoluteValue E (inertLeviDetHom n E p : E) : ℝ)
      (NNRat.cast_pos.mpr ((TauCeti.normalizedAbsoluteValue E).pos
        (Units.ne_zero (inertLeviDetHom n E p)))).ne'
  map_one' := Units.ext <| by simp
  map_mul' p₁ p₂ := Units.ext <| by simp [map_mul]

@[simp, grind =] theorem coe_inertSiegelModulus_apply {n : ℕ} {E : Type*} [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [StarRing E]
    (p : siegelParabolic n E) :
    (inertSiegelModulus n E p : ℝ) =
      (TauCeti.normalizedAbsoluteValue E (inertLeviDetHom n E p : E) : ℝ) := by rfl

theorem abs_coe_inertSiegelModulus {n : ℕ} {E : Type*} [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [StarRing E]
    (p : siegelParabolic n E) :
    |(inertSiegelModulus n E p : ℝ)| =
      (TauCeti.normalizedAbsoluteValue E (inertLeviDetHom n E p : E) : ℝ) := by
  rw [coe_inertSiegelModulus_apply]
  exact abs_of_nonneg (NNRat.cast_nonneg _)

/-- Triviality of `siegelFactor` on $P_S(E) \cap K_{2n}$ at an inert place. -/
theorem inertSiegelPK_trivial {n : ℕ} {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [StarRing E]
    (χ₀ : ℂˣ) (s : ℂ) (p : siegelParabolic n E)
    (hpK : (p : unitaryGroupNN n E) ∈ inertSiegelCompact n E) :
    siegelFactor (siegelParabolic n E) (inertSiegelChar n E χ₀) (inertSiegelModulus n E) n s p =
      1 := by
  obtain ⟨b, hb⟩ := eq_siegelUnipotent_mul_siegelLeviHom p
  have hone : (1 : unitaryGroupNN n E) =
      siegelUnipotent (0 : HermitianMat n E) * siegelLeviHom n E 1 := by
    simp [siegelUnipotent_zero]
  let k₁ : inertSiegelCompact n E := 1
  let k₂ : inertSiegelCompact n E := ⟨(p : unitaryGroupNN n E), hpK⟩
  have heq : (p : unitaryGroupNN n E) * k₁ = (1 : siegelParabolic n E) * k₂ := by
    simp [k₁, k₂]
  have hval := inert_siegel_iwasawa_levi_det_valuation heq hb hone
  simp only [Units.val_one, Matrix.det_one, map_one] at hval
  have hv : TauCeti.normalizedValuation E (inertLeviDetHom n E p) = 1 := by
    rw [TauCeti.normalizedValuation_eq_one_iff, inertLeviDetHom_coe]; exact hval
  have ha : (TauCeti.normalizedAbsoluteValue E (inertLeviDetHom n E p : E) : ℝ) = 1 := by
    rw [TauCeti.normalizedAbsoluteValue_coe, hv, toAdd_one, neg_zero, zpow_zero, NNRat.cast_one]
  rw [siegelFactor_def, inertSiegelChar_apply, hv, toAdd_one, zpow_zero,
    abs_coe_inertSiegelModulus, ha, Complex.ofReal_one, Complex.one_cpow, mul_one]

/-- The diagonal Cartan element $\mathrm{diag}(\pi_F^k, \pi_F^{-k}) \in U(J_2)$ in $U(1, 1)$. -/
def inertU11CartanDiag {F E : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hstar : ∀ x : E, star x = σ x) (π : Fˣ) (k : ℤ) :
    U (canonicalInertSkewForm 2 E 1).val :=
  let πE : Eˣ := Units.map (algebraMap F E : F →* E) π
  ⟨{ val := Matrix.diagonal ![((πE : E) ^ k), ((πE : E) ^ (-k))]
     inv := Matrix.diagonal ![((πE : E) ^ (-k)), ((πE : E) ^ k)]
     val_inv := by
       rw [Matrix.diagonal_mul_diagonal]
       ext i j; fin_cases i <;> fin_cases j <;>
         simp [mul_inv_cancel₀ (zpow_ne_zero _ (Units.ne_zero πE)),
           inv_mul_cancel₀ (zpow_ne_zero _ (Units.ne_zero πE))]
     inv_val := by
       rw [Matrix.diagonal_mul_diagonal]
       ext i j; fin_cases i <;> fin_cases j <;>
         simp [mul_inv_cancel₀ (zpow_ne_zero _ (Units.ne_zero πE)),
           inv_mul_cancel₀ (zpow_ne_zero _ (Units.ne_zero πE))] }, by
    rw [mem_U_iff, canonicalInertSkewForm_even (by decide),
      ConjugateSelfDualBaseChange.antiDiagAltGL_val]
    have hπE : star (πE : E) = (πE : E) := by
      rw [hstar]; exact σ.commutes (π : F)
    have hpow : ∀ m : ℤ, star ((πE : E) ^ m) = (πE : E) ^ m := fun m ↦ by
      rw [star_zpow₀, hπE]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hpow,
        ConjugateSelfDualBaseChange.antiDiagAltMatrix_apply,
        mul_inv_cancel₀ (zpow_ne_zero _ (Units.ne_zero πE)),
        inv_mul_cancel₀ (zpow_ne_zero _ (Units.ne_zero πE))]⟩

@[simp, grind =] theorem inertU11CartanDiag_coe {F E : Type*} [Field F] [Field E] [Algebra F E]
    [StarRing E] (σ : E ≃ₐ[F] E) (hstar : ∀ x : E, star x = σ x) (π : Fˣ) (k : ℤ) :
    (inertU11CartanDiag σ hstar π k).1.val =
      Matrix.diagonal ![((algebraMap F E (π : F)) ^ k), ((algebraMap F E (π : F)) ^ (-k))] := by
  rfl

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [left; right] <;> rfl

private lemma inertU11_iwasawa_decomp {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hstar : ∀ x : E, star x = σ x)
    {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) (k : ℕ)
    (hH : (canonicalInertSkewForm 2 E 1).valᴴ = -(canonicalInertSkewForm 2 E 1).val)
    (δ : 𝒪[E]) (hδ : (δ : E) + star (δ : E) = 1) :
    ∃ (p : siegelParabolic 2 E) (k₀ : inertSiegelCompact 2 E),
      cayleyDoublingEmbed (canonicalInertSkewForm 2 E 1) hH (δ : E) hδ
        (inertU11CartanDiag σ hstar π (k : ℤ), 1) =
          (p : unitaryGroupNN 2 E) * (k₀ : unitaryGroupNN 2 E) ∧
        p.1.1.val.toBlocks₂₂ = !![(algebraMap F E (π : F)) ^ (-(k : ℤ)), 0; 0, 1] := by
  have hstar_int : ∀ x : E, x ∈ 𝒪[E] → star x ∈ 𝒪[E] := fun x hx ↦ by
    rw [hstar, Valuation.mem_integer_iff, AlgEquiv.valuation_eq]; exact hx
  let πE : Eˣ := Units.map (algebraMap F E : F →* E) π
  have hπE_val : TauCeti.normalizedValuation E πE = Multiplicative.ofAdd 1 := by
    rw [TauCeti.IsUnramified.normalizedValuation_algebraMap, (TauCeti.isUniformizer_def π).mp hπ]
  have hπE_int : (πE : E) ∈ 𝒪[E] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, hπE_val, toAdd_ofAdd]; omega
  have hπE_pow_int : ((πE : E) ^ k) ∈ 𝒪[E] := (𝒪[E]).pow_mem hπE_int k
  have hπE_star : star (πE : E) = (πE : E) := by rw [hstar]; exact σ.commutes (π : F)
  let pk : E := (πE : E) ^ k
  let pki : E := (πE : E) ^ (-(k : ℤ))
  have hstar_pk : star pk = pk := by dsimp [pk]; rw [star_pow, hπE_star]
  have hpk_mul : pk * pki = 1 := by
    dsimp [pk, pki]
    rw [← zpow_natCast, ← zpow_add₀ (Units.ne_zero πE), add_neg_cancel, zpow_zero]
  let Ak : Matrix (Fin 2) (Fin 2) E := 1
  let Bk : Matrix (Fin 2) (Fin 2) E := !![0, -(δ : E); -(star (δ : E)), 0]
  let Ck : Matrix (Fin 2) (Fin 2) E := !![0, 1 - pk; 1 - pk, 0]
  let Dk : Matrix (Fin 2) (Fin 2) E :=
    !![star (δ : E) * pk + (δ : E), 0; 0, star (δ : E) + (δ : E) * pk]
  let k₀Mat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) E := Matrix.fromBlocks Ak Bk Ck Dk
  let k₀InvMat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) E :=
    Matrix.fromBlocks Dkᴴ (-Bkᴴ) (-Ckᴴ) Akᴴ
  have hDkH : Dkᴴ = !![pk * (δ : E) + star (δ : E), 0; 0, (δ : E) + pk * star (δ : E)] := by
    ext i j; rw [Matrix.conjTranspose_apply]; dsimp only [Dk]
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · change star (star (δ : E) * pk + (δ : E)) =
      _; rw [star_add, star_mul, hstar_pk, star_star]; rfl
    · exact star_zero E
    · exact star_zero E
    · change star (star (δ : E) + (δ : E) * pk) =
      _; rw [star_add, star_mul, hstar_pk, star_star]; rfl
  have hCkH : Ckᴴ = !![0, 1 - pk; 1 - pk, 0] := by
    ext i j; rw [Matrix.conjTranspose_apply]; dsimp only [Ck]
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · exact star_zero E
    · change star (1 - pk) = _; rw [star_sub, star_one, hstar_pk]; rfl
    · change star (1 - pk) = _; rw [star_sub, star_one, hstar_pk]; rfl
    · exact star_zero E
  have hBkH : Bkᴴ = Bk := by
    ext i j; rw [Matrix.conjTranspose_apply]; dsimp only [Bk]
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · exact star_zero E
    · change star (-(star (δ : E))) = -(δ : E); rw [star_neg, star_star]
    · change star (-(δ : E)) = -(star (δ : E)); exact star_neg _
    · exact star_zero E
  have hCDk : Ck * Dkᴴ = Dk * Ckᴴ := by
    rw [hDkH, hCkH]; ext i j; dsimp only [Ck, Dk]
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have hABk : Ak * Bkᴴ = Bk * Akᴴ := by
    dsimp [Ak]; rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one, hBkH]
  have hADBCk : Ak * Dkᴴ - Bk * Ckᴴ = 1 := by
    dsimp only [Ak]; rw [Matrix.one_mul, hDkH, hCkH]
    ext i j; rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      change (pk * (δ : E) + star (δ : E)) - (0 * 0 + -(δ : E) * (1 - pk)) = 1
      linear_combination hδ
    | ⟨0, _⟩, ⟨1, _⟩ => change (0 : E) - (0 * (1 - pk) + -(δ : E) * 0) = 0; ring
    | ⟨1, _⟩, ⟨0, _⟩ => change (0 : E) - (-(star (δ : E)) * 0 + 0 * (1 - pk)) = 0; ring
    | ⟨1, _⟩, ⟨1, _⟩ =>
      change ((δ : E) + pk * star (δ : E)) - (-(star (δ : E)) * (1 - pk) + 0 * 0) = 1
      linear_combination hδ
  have hk₀_unit : k₀Mat * splitSkewForm 2 E * k₀Matᴴ = splitSkewForm 2 E := by
    rw [splitSkewForm_def, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
      zero_add, add_zero, fromBlocks_inj]
    refine ⟨by rw [hABk, neg_add_cancel],
      by rw [add_comm, ← sub_eq_add_neg]; exact hADBCk, ?_,
      by rw [hCDk, neg_add_cancel]⟩
    have h21 := congrArg Matrix.conjTranspose hADBCk
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, conjTranspose_one] at h21
    dsimp only [Ak] at h21 ⊢
    rw [Matrix.mul_one] at h21
    rw [conjTranspose_one, Matrix.mul_one]
    have h21' := congrArg Neg.neg h21
    rw [neg_sub, sub_eq_add_neg, add_comm] at h21'
    exact h21'
  have hk₀_mul : k₀Mat * k₀InvMat = 1 := by
    have hneg : k₀InvMat = -(splitSkewForm 2 E * k₀Matᴴ * splitSkewForm 2 E) := by
      dsimp [k₀Mat, k₀InvMat]
      rw [splitSkewForm_def, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
        fromBlocks_neg, fromBlocks_inj]
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
        Matrix.neg_mul, zero_add, add_zero, neg_neg, true_and]
    rw [hneg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hk₀_unit,
      splitSkewForm_mul_self, neg_neg]
  let k₀GL : GL (Fin 2 ⊕ Fin 2) E := ⟨k₀Mat, k₀InvMat, hk₀_mul, mul_eq_one_comm.mpr hk₀_mul⟩
  let k₀ : unitaryGroupNN 2 E := ⟨k₀GL, (mem_unitaryGroupNN_iff).mpr hk₀_unit⟩
  have hk₀_mem : k₀ ∈ inertSiegelCompact 2 E := by
    have hδs : star (δ : E) ∈ 𝒪[E] := hstar_int _ δ.2
    have hAk : ∀ i j, Ak i j ∈ 𝒪[E] := fun i j ↦ by
      dsimp only [Ak]; rw [Matrix.one_apply]
      split_ifs <;> [exact (𝒪[E]).one_mem; exact (𝒪[E]).zero_mem]
    have hBk : ∀ i j, Bk i j ∈ 𝒪[E] := fun i j ↦ by
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => change (0 : E) ∈ 𝒪[E]; exact (𝒪[E]).zero_mem
      | ⟨0, _⟩, ⟨1, _⟩ => change -(δ : E) ∈ 𝒪[E]; exact neg_mem δ.2
      | ⟨1, _⟩, ⟨0, _⟩ => change -(star (δ : E)) ∈ 𝒪[E]; exact neg_mem hδs
    have hCk : ∀ i j, Ck i j ∈ 𝒪[E] := fun i j ↦ by
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => change (0 : E) ∈ 𝒪[E]; exact (𝒪[E]).zero_mem
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ =>
        change 1 - pk ∈ 𝒪[E]; exact sub_mem (𝒪[E]).one_mem hπE_pow_int
    have hDk : ∀ i j, Dk i j ∈ 𝒪[E] := fun i j ↦ by
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        change star (δ : E) * pk + (δ : E) ∈ 𝒪[E]; exact add_mem (mul_mem hδs hπE_pow_int) δ.2
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => change (0 : E) ∈ 𝒪[E]; exact (𝒪[E]).zero_mem
      | ⟨1, _⟩, ⟨1, _⟩ =>
        change star (δ : E) + (δ : E) * pk ∈ 𝒪[E]; exact add_mem hδs (mul_mem δ.2 hπE_pow_int)
    rw [mem_inertSiegelCompact_iff, GeneralLinearGroup.mem_integralSubgroup_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rcases i with i | i <;> rcases j with j | j <;>
        [exact hAk i j; exact hBk i j; exact hCk i j; exact hDk i j]
    · rcases i with i | i <;> rcases j with j | j <;>
        [exact hstar_int _ (hDk j i); exact neg_mem (hstar_int _ (hBk j i));
          exact neg_mem (hstar_int _ (hCk j i)); exact hstar_int _ (hAk j i)]
  let gEmbed := cayleyDoublingEmbed (canonicalInertSkewForm 2 E 1) hH (δ : E) hδ
    (inertU11CartanDiag σ hstar π (k : ℤ), 1)
  have hH_val : (canonicalInertSkewForm 2 E 1).val = !![0, (1 : E); -1, 0] := by
    rw [canonicalInertSkewForm_even (by decide), ConjugateSelfDualBaseChange.antiDiagAltGL_val]
    ext i j; rw [ConjugateSelfDualBaseChange.antiDiagAltMatrix_apply]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => dsimp only; split_ifs with h <;> [omega; rfl]
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp only; split_ifs with h <;> [exact pow_zero _; omega]
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only; split_ifs with h <;> [exact pow_one _; omega]
  have hH_inv_val : ((canonicalInertSkewForm 2 E 1)⁻¹).val = !![0, (-1 : E); 1, 0] := by
    rw [canonicalInertSkewForm_even (by decide), ConjugateSelfDualBaseChange.antiDiagAltGL_inv_val,
      ← ConjugateSelfDualBaseChange.antiDiagAltGL_val, ← canonicalInertSkewForm_even (by decide),
      hH_val]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hSinv_eq :
      ((cayleyDoublingGL (canonicalInertSkewForm 2 E 1) (δ : E) hδ)⁻¹ :
        GL (Fin 2 ⊕ Fin 2) E).val =
        Matrix.fromBlocks (star (δ : E) • (1 : Matrix (Fin 2) (Fin 2) E)) (-((δ : E) • 1))
          (-((canonicalInertSkewForm 2 E 1)⁻¹).val)
          (-((canonicalInertSkewForm 2 E 1)⁻¹).val) :=
    coe_cayleyDoublingGL_inv (n := 2) (E := E) (canonicalInertSkewForm 2 E 1) (δ : E) hδ
  have hg_eq : gEmbed.1.val =
      Matrix.fromBlocks (star (δ : E) • (1 : Matrix (Fin 2) (Fin 2) E)) (-((δ : E) • 1))
        (-!![0, (-1 : E); 1, 0]) (-!![0, (-1 : E); 1, 0]) *
      Matrix.fromBlocks !![pk, 0; 0, pki] 0 0 (1 : Matrix (Fin 2) (Fin 2) E) *
      Matrix.fromBlocks 1 (-((δ : E) • !![0, (1 : E); -1, 0])) (-1)
        (-(star (δ : E) • !![0, (1 : E); -1, 0])) := by
    have h0 := cayleyDoublingEmbed_coe (n := 2) (E := E)
      (canonicalInertSkewForm 2 E 1) hH (δ : E) hδ (inertU11CartanDiag σ hstar π (k : ℤ), 1)
    have hdiag_eq : Matrix.diagonal ![pk, pki] = !![pk, 0; 0, pki] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hp1 : (inertU11CartanDiag σ hstar π (k : ℤ)).1.val = !![pk, 0; 0, pki] := by
      rw [inertU11CartanDiag_coe, ← hdiag_eq]
      congr 1; ext i; match i with | ⟨0, _⟩ => exact zpow_natCast _ k | ⟨1, _⟩ => rfl
    have hp2 : ((1 : U (canonicalInertSkewForm 2 E 1).val).1 : Matrix (Fin 2) (Fin 2) E) = 1 := by
      rw [OneMemClass.coe_one, Units.val_one]
    change (cayleyDoublingEmbed (canonicalInertSkewForm 2 E 1) hH (δ : E) hδ
      (inertU11CartanDiag σ hstar π (k : ℤ), 1)).1.val = _
    rw [h0, hSinv_eq, cayleyDoublingMatrix_def, hp1, hp2, hH_val, hH_inv_val]
  have hg21 : gEmbed.1.val.toBlocks₂₁ = !![0, -(1 - pki); 1 - pk, 0] := by
    rw [hg_eq, fromBlocks_multiply, fromBlocks_multiply, toBlocks_fromBlocks₂₁]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.mul_one,
      Matrix.neg_mul, neg_neg]
    ext i j
    rw [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have hg22 : gEmbed.1.val.toBlocks₂₂ =
      !![(δ : E) * pki + star (δ : E), 0; 0, (δ : E) * pk + star (δ : E)] := by
    rw [hg_eq, fromBlocks_multiply, fromBlocks_multiply, toBlocks_fromBlocks₂₂]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_smul, smul_neg, neg_neg]
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  let p₀ : unitaryGroupNN 2 E := gEmbed * k₀⁻¹
  have hp₀_par : p₀ ∈ siegelParabolic 2 E := by
    rw [PaperLib.UnitarySiegelEisenstein.mem_siegelParabolic_iff]
    change (gEmbed.1.val * (k₀⁻¹).1.val).toBlocks₂₁ = 0
    have hkinv : (k₀⁻¹).1.val = k₀InvMat := rfl
    rw [← fromBlocks_toBlocks gEmbed.1.val, hkinv, fromBlocks_multiply, toBlocks_fromBlocks₂₁,
      hg21, hg22, hDkH, hCkH, Matrix.mul_neg]
    ext i j
    rw [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp only [Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · ring
    · linear_combination ((δ : E) + star (δ : E)) * hpk_mul
    · ring
    · ring
  have hp₀22 : p₀.1.val.toBlocks₂₂ = !![pki, 0; 0, 1] := by
    change (gEmbed.1.val * (k₀⁻¹).1.val).toBlocks₂₂ = _
    have hkinv : (k₀⁻¹).1.val = k₀InvMat := rfl
    rw [← fromBlocks_toBlocks gEmbed.1.val, hkinv, fromBlocks_multiply, toBlocks_fromBlocks₂₂,
      hg21, hg22, hBkH, Matrix.mul_neg]
    dsimp only [Ak, Bk]; rw [conjTranspose_one, Matrix.mul_one]
    ext i j
    rw [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · calc -(0 * 0 + -(1 - pki) * -(star (δ : E))) + ((δ : E) * pki + star (δ : E))
          = ((δ : E) + star (δ : E)) * pki := by ring
        _ = pki := by rw [hδ, one_mul]
    · ring
    · ring
    · calc -((1 - pk) * -(δ : E) + 0 * 0) + ((δ : E) * pk + star (δ : E))
          = (δ : E) + star (δ : E) := by ring
        _ = 1 := hδ
  exact ⟨⟨p₀, hp₀_par⟩, ⟨k₀, hk₀_mem⟩, (inv_mul_cancel_right gEmbed k₀).symm, hp₀22⟩

/-- **Inert $U(1, 1)$ Cartan evaluation of the normalized spherical Siegel section** (valid in
all residue characteristics, including $2$): for an integral trace-one parameter
$\delta \in \mathcal{O}_E$ and $g_k = \mathrm{diag}(\pi_F^k, \pi_F^{-k})$ ($k \in \mathbb{N}$),
$$f_s^0(\iota_2(g_k, 1)) = \chi_0^k \, q_F^{-2k(s + 1)}.$$ -/
theorem sphericalSiegelSection_inert_u11_cartan {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ x : E, star x = σ x)
    (χ₀ : ℂˣ) (s : ℂ) {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) (k : ℕ) :
    let hH : (canonicalInertSkewForm 2 E 1).valᴴ = -(canonicalInertSkewForm 2 E 1).val :=
      canonicalInertSkewForm_even_conjTranspose (by decide) 1
    ∀ (δ : 𝒪[E]) (hδ : (δ : E) + star (δ : E) = 1),
      sphericalSiegelSection (unitaryGroupNN 2 E) (siegelParabolic 2 E) (inertSiegelCompact 2 E)
        (exists_inert_siegel_iwasawa σ hσ hstar 2)
        (inertSiegelChar 2 E χ₀) (inertSiegelModulus 2 E) 2 s
        (inertSiegelPK_trivial χ₀ s)
        (cayleyDoublingEmbed (canonicalInertSkewForm 2 E 1) hH (δ : E) hδ
          (inertU11CartanDiag σ hstar π (k : ℤ), 1)) =
        (χ₀ : ℂ) ^ (k : ℤ) * ((Nat.card 𝓀[F] : ℂ) ^ (-(2 * (k : ℂ) * (s + 1)))) := by
  intro hH δ hδ
  obtain ⟨p, k₀, hdecomp, hp₀22⟩ := inertU11_iwasawa_decomp σ hstar hπ k hH δ hδ
  let πE : Eˣ := Units.map (algebraMap F E : F →* E) π
  have hπE_val : TauCeti.normalizedValuation E πE = Multiplicative.ofAdd 1 := by
    rw [TauCeti.IsUnramified.normalizedValuation_algebraMap, (TauCeti.isUniformizer_def π).mp hπ]
  have hπE_star : star (πE : E) = (πE : E) := by rw [hstar]; exact σ.commutes (π : F)
  let pk : E := (πE : E) ^ k
  let pki : E := (πE : E) ^ (-(k : ℤ))
  have hstar_zpow : ∀ m : ℤ, star ((πE : E) ^ m) = (πE : E) ^ m := fun m ↦ by
    rw [star_zpow₀, hπE_star]
  have hpk_mul : pk * pki = 1 := by
    dsimp [pk, pki]
    rw [← zpow_natCast, ← zpow_add₀ (Units.ne_zero πE), add_neg_cancel, zpow_zero]
  rw [hdecomp, sphericalSiegelSection_apply_mul _ _ _ _ _ _ _ _ _ p k₀, siegelFactor_def]
  obtain ⟨b, hb⟩ := eq_siegelUnipotent_mul_siegelLeviHom p
  set a := siegelParabolicLeviHom 2 E p
  have ha22 : ((a⁻¹).val)ᴴ = !![pki, 0; 0, 1] := by
    have h22 : p.1.1.val.toBlocks₂₂ = ((a⁻¹).val)ᴴ := by
      rw [hb, Subgroup.coe_mul, Units.val_mul, siegelUnipotent_coe, siegelLeviHom_coe,
        fromBlocks_multiply, toBlocks_fromBlocks₂₂, Matrix.zero_mul, zero_add, Matrix.one_mul]
    exact h22.symm.trans hp₀22
  have hainv_val : (a⁻¹).val = !![pki, 0; 0, 1] := by
    have h := congrArg Matrix.conjTranspose ha22
    rw [conjTranspose_conjTranspose] at h
    rw [h]
    ext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact hstar_zpow _
    | ⟨0, _⟩, ⟨1, _⟩ => exact star_zero E
    | ⟨1, _⟩, ⟨0, _⟩ => exact star_zero E
    | ⟨1, _⟩, ⟨1, _⟩ => exact star_one E
  have hdet_inv : (a⁻¹).val.det = pki := by
    rw [hainv_val, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, sub_zero]
  have hdet : inertLeviDetHom 2 E p = πE ^ k := Units.ext <| by
    have hmul : a.val.det * (a⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [hdet_inv] at hmul
    rw [inertLeviDetHom_coe, Units.val_pow_eq_pow_val]
    exact mul_right_cancel₀ (zpow_ne_zero _ (Units.ne_zero πE)) (hmul.trans hpk_mul.symm)
  have hnv : Multiplicative.toAdd (TauCeti.normalizedValuation E (inertLeviDetHom 2 E p)) = k := by
    rw [hdet, ← zpow_natCast,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπE_val, toAdd_ofAdd]
  have hqE : (Nat.card 𝓀[E] : ℝ) = (Nat.card 𝓀[F] : ℝ) ^ 2 := by
    have hc : Nat.card 𝓀[E] = Nat.card 𝓀[F] ^ 2 := by
      rw [TauCeti.natCard_residueField (K := F) (L := E),
        TauCeti.IsUnramified.inertiaDegree_eq_finrank (K := F) (L := E),
        Algebra.IsQuadraticExtension.finrank_eq_two]
    exact_mod_cast hc
  have hqF_pos : (0 : ℝ) < Nat.card 𝓀[F] := by exact_mod_cast Nat.card_pos (α := 𝓀[F])
  have hna : (TauCeti.normalizedAbsoluteValue E (inertLeviDetHom 2 E p : E) : ℝ) =
      (Nat.card 𝓀[F] : ℝ) ^ (-(2 * (k : ℤ))) := by
    rw [TauCeti.normalizedAbsoluteValue_coe, hnv]
    push_cast
    rw [hqE, ← zpow_natCast, ← _root_.zpow_mul]
    congr 1; ring
  have hqF_arg : (((Nat.card 𝓀[F] : ℝ) : ℂ)).arg = 0 :=
    Complex.arg_ofReal_of_nonneg hqF_pos.le
  rw [inertSiegelChar_apply, hnv, abs_coe_inertSiegelModulus, hna, Complex.ofReal_zpow,
    ← Complex.cpow_int_mul'
      (by rw [hqF_arg, mul_zero]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hqF_arg, mul_zero]; exact Real.pi_pos.le)]
  congr 1
  congr 1
  push_cast
  ring

/-- Symmetric negative-exponent inert $U(1, 1)$ Cartan evaluation via $K_2$-bi-invariance
($J_2 \in K_2$ conjugates $\mathrm{diag}(\pi_F^k, \pi_F^{-k})$ to
$\mathrm{diag}(\pi_F^{-k}, \pi_F^k)$). -/
theorem sphericalSiegelSection_inert_u11_cartan_neg {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ x : E, star x = σ x)
    (χ₀ : ℂˣ) (s : ℂ) {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) (k : ℕ) :
    let hH : (canonicalInertSkewForm 2 E 1).valᴴ = -(canonicalInertSkewForm 2 E 1).val :=
      canonicalInertSkewForm_even_conjTranspose (by decide) 1
    ∀ (δ : 𝒪[E]) (hδ : (δ : E) + star (δ : E) = 1),
      sphericalSiegelSection (unitaryGroupNN 2 E) (siegelParabolic 2 E) (inertSiegelCompact 2 E)
        (exists_inert_siegel_iwasawa σ hσ hstar 2)
        (inertSiegelChar 2 E χ₀) (inertSiegelModulus 2 E) 2 s
        (inertSiegelPK_trivial χ₀ s)
        (cayleyDoublingEmbed (canonicalInertSkewForm 2 E 1) hH (δ : E) hδ
          (inertU11CartanDiag σ hstar π (-(k : ℤ)), 1)) =
        (χ₀ : ℂ) ^ (k : ℤ) * ((Nat.card 𝓀[F] : ℂ) ^ (-(2 * (k : ℂ) * (s + 1)))) := by
  intro hH δ hδ
  have hstar_int : ∀ x : E, x ∈ 𝒪[E] → star x ∈ 𝒪[E] := fun x hx ↦ by
    rw [hstar, Valuation.mem_integer_iff, AlgEquiv.valuation_eq]; exact hx
  have hHint : canonicalInertSkewForm 2 E 1 ∈ GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[E] :=
    canonicalInertSkewForm_mem_integral (𝒪[E]).one_mem (𝒪[E]).one_mem
  let w : U (canonicalInertSkewForm 2 E 1).val :=
    ⟨canonicalInertSkewForm 2 E 1, by
      rw [mem_U_iff, hH, Matrix.mul_neg]
      have hJ : (canonicalInertSkewForm 2 E 1).val * (canonicalInertSkewForm 2 E 1).val = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [ConjugateSelfDualBaseChange.antiDiagAltMatrix_apply,
            Matrix.mul_apply, Fin.sum_univ_two]
      rw [hJ, Matrix.neg_mul, Matrix.one_mul, neg_neg]⟩
  have hw_mem : w ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val := by
    rw [mem_inertUnitaryCompact_iff]; exact hHint
  have hconj : inertU11CartanDiag σ hstar π (-(k : ℤ)) =
      w * inertU11CartanDiag σ hstar π (k : ℤ) * w⁻¹ := by
    apply Subtype.ext; apply Units.ext
    have hw_inv : (w⁻¹).1.val = -(canonicalInertSkewForm 2 E 1).val := by
      change (w.1⁻¹).val = _
      simp only [w, canonicalInertSkewForm_even (n := 2) (by decide),
        ConjugateSelfDualBaseChange.antiDiagAltGL_inv_val,
        ConjugateSelfDualBaseChange.antiDiagAltGL_val,
        ConjugateSelfDualBaseChange.antiDiagAltMatrix_transpose]
      norm_num
    change (inertU11CartanDiag σ hstar π (-(k : ℤ))).1.val =
      w.1.val * (inertU11CartanDiag σ hstar π (k : ℤ)).1.val * (w⁻¹).1.val
    rw [hw_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [w, inertU11CartanDiag_coe,
        ConjugateSelfDualBaseChange.antiDiagAltMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hconj]
  have hbi := sphericalSiegelSection_doubling_biinvariant (canonicalInertSkewForm 2 E 1) hH
    (δ : E) hδ (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val) (inertSiegelCompact 2 E)
    (fun k₁ hk₁ k₂ hk₂ ↦ cayleyDoublingEmbed_inert_mem_compact hH hHint hδ hstar_int hk₁ hk₂)
    (inertSiegelChar 2 E χ₀) (inertSiegelModulus 2 E) s (inertSiegelPK_trivial χ₀ s)
    (sphericalSiegelSection_mem (unitaryGroupNN 2 E) (siegelParabolic 2 E) (inertSiegelCompact 2 E)
      (exists_inert_siegel_iwasawa σ hσ hstar 2) (inertSiegelChar 2 E χ₀)
      (inertSiegelModulus 2 E) 2 s (inertSiegelPK_trivial χ₀ s))
    (fun g k₀ ↦ sphericalSiegelSection_mul_right (unitaryGroupNN 2 E) (siegelParabolic 2 E)
      (inertSiegelCompact 2 E) (exists_inert_siegel_iwasawa σ hσ hstar 2)
      (inertSiegelChar 2 E χ₀) (inertSiegelModulus 2 E) 2 s (inertSiegelPK_trivial χ₀ s) g k₀)
    hw_mem ((inertUnitaryCompact _).inv_mem hw_mem) (inertU11CartanDiag σ hstar π (k : ℤ))
  rw [hbi]
  exact sphericalSiegelSection_inert_u11_cartan σ hσ hstar χ₀ s hπ k δ hδ

end InertCartanEvaluation

section Witnesses

/-- Concrete $p$-adic ($p = 2$, $\mathrm{GL}_1$) non-vacuity witness for split Cartan evaluation
at both $\lambda = 1$ and $\lambda = -1$. -/
theorem witness_sphericalSiegelSection_split_padic (α₁ α₂ : ℂˣ) (s : ℂ) :
    let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
    let lamPos : Multiplicative (Fin 1 → ℤ) := Multiplicative.ofAdd ![1]
    let lamNeg : Multiplicative (Fin 1 → ℤ) := Multiplicative.ofAdd ![-1]
    sphericalSiegelSection (unitaryGroupNN 1 (SwapProd ℚ_[2])) (siegelParabolic 1 (SwapProd ℚ_[2]))
        (splitSiegelCompact 1 ℚ_[2]) (exists_split_siegel_iwasawa)
        (splitSiegelChar 1 ℚ_[2] α₁ α₂) (splitSiegelModulus 1 ℚ_[2]) 1 s
        (splitSiegelPK_trivial α₁ α₂ s)
        (cayleyDoublingEmbed (splitUnitaryForm 1 ℚ_[2]) (conjTranspose_splitUnitaryForm 1 ℚ_[2])
          (splitTraceOne ℚ_[2]) (splitTraceOne_add_star ℚ_[2])
          ((splitUnitaryEquivGL 1 ℚ_[2]).symm
            (Matrix.GeneralLinearGroup.cartanDiag π₂ lamPos), 1)) =
        (α₁ : ℂ) * (2 : ℂ) ^ (-(s + 1 / 2)) ∧
      sphericalSiegelSection (unitaryGroupNN 1 (SwapProd ℚ_[2]))
        (siegelParabolic 1 (SwapProd ℚ_[2])) (splitSiegelCompact 1 ℚ_[2])
        (exists_split_siegel_iwasawa) (splitSiegelChar 1 ℚ_[2] α₁ α₂)
        (splitSiegelModulus 1 ℚ_[2]) 1 s (splitSiegelPK_trivial α₁ α₂ s)
        (cayleyDoublingEmbed (splitUnitaryForm 1 ℚ_[2]) (conjTranspose_splitUnitaryForm 1 ℚ_[2])
          (splitTraceOne ℚ_[2]) (splitTraceOne_add_star ℚ_[2])
          ((splitUnitaryEquivGL 1 ℚ_[2]).symm
            (Matrix.GeneralLinearGroup.cartanDiag π₂ lamNeg), 1)) =
        (α₂ : ℂ) * (2 : ℂ) ^ (-(s + 1 / 2)) := by
  intro π₂ lamPos lamNeg
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hπ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ :=
    TauCeti.Padic.isUniformizer_natCast_self 2
  have hq : (Nat.card 𝓀[ℚ_[2]] : ℂ) = 2 := by
    rw [Padic.natCard_residueField]; norm_num
  refine ⟨?_, ?_⟩
  · have h := sphericalSiegelSection_split_cartanDiag (n := 1) (F := ℚ_[2]) α₁ α₂ s hπ lamPos
    simpa [lamPos, hq] using h
  · have h := sphericalSiegelSection_split_cartanDiag (n := 1) (F := ℚ_[2]) α₁ α₂ s hπ lamNeg
    simpa [lamNeg, hq] using h

/-- Frobenius automorphism of $\mathbb{Q}_2(\sqrt{5}) / \mathbb{Q}_2$ is nontrivial. -/
theorem dyadic_frobenius_ne_one :
    TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive) ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun f : TauCeti.DyadicSqrtFive ≃ₐ[ℚ_[2]] TauCeti.DyadicSqrtFive ↦
    f TauCeti.DyadicSqrtFive.sqrtFive) h
  rw [TauCeti.DyadicSqrtFive.frobeniusAlgEquiv_sqrtFive, AlgEquiv.one_apply] at h1
  have h2s : 2 * TauCeti.DyadicSqrtFive.sqrtFive = 0 := by
    have := add_eq_zero_iff_eq_neg.mpr h1.symm; simpa [two_mul] using this
  have h20 : (20 : TauCeti.DyadicSqrtFive) = 0 := by
    calc (20 : TauCeti.DyadicSqrtFive)
        = (2 * TauCeti.DyadicSqrtFive.sqrtFive) ^ 2 := by
          rw [mul_pow, TauCeti.DyadicSqrtFive.sqrtFive_sq]; norm_num
      _ = 0 := by rw [h2s]; norm_num
  norm_num at h20

/-- Concrete dyadic ($p = 2$, residue characteristic $2$) inert $U(1, 1)$ non-vacuity witness
over $\mathbb{Q}_2(\sqrt{5}) / \mathbb{Q}_2$. -/
theorem witness_sphericalSiegelSection_inert_dyadic (χ₀ : ℂˣ) (s : ℂ) :
    ∃ (starE : StarRing TauCeti.DyadicSqrtFive)
      (hstar : ∀ x : TauCeti.DyadicSqrtFive, @Star.star _ starE.toStar x =
        TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive) x)
      (hH : let _ := starE; (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).valᴴ =
          -(canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val)
      (δ : 𝒪[TauCeti.DyadicSqrtFive]) (hδ : let _ := starE; (δ : TauCeti.DyadicSqrtFive) +
        star (δ : TauCeti.DyadicSqrtFive) = 1),
      let _ := starE
      let σ := TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive)
      let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
      sphericalSiegelSection (unitaryGroupNN 2 TauCeti.DyadicSqrtFive)
        (siegelParabolic 2 TauCeti.DyadicSqrtFive)
        (inertSiegelCompact 2 TauCeti.DyadicSqrtFive)
        (exists_inert_siegel_iwasawa σ dyadic_frobenius_ne_one hstar 2)
        (inertSiegelChar 2 TauCeti.DyadicSqrtFive χ₀)
        (inertSiegelModulus 2 TauCeti.DyadicSqrtFive) 2 s
        (inertSiegelPK_trivial χ₀ s)
        (cayleyDoublingEmbed (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1) hH (δ : _) hδ
          (inertU11CartanDiag σ hstar π₂ 1, 1)) =
        (χ₀ : ℂ) * (2 : ℂ) ^ (-(2 * (s + 1))) := by
  let σ := TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive)
  have hσ : σ ≠ 1 := dyadic_frobenius_ne_one
  let starE : StarRing TauCeti.DyadicSqrtFive := involutiveStarRing σ hσ
  let _ : StarRing TauCeti.DyadicSqrtFive := starE
  have hstar : ∀ x : TauCeti.DyadicSqrtFive, star x = σ x := involutiveStarRing_star σ hσ
  have hH : (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).valᴴ =
      -(canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val :=
    canonicalInertSkewForm_even_conjTranspose (by decide) 1
  obtain ⟨δ, hδ⟩ := exists_trace_one_mem_integerRing σ hσ
  have hδs : (δ : TauCeti.DyadicSqrtFive) + star (δ : TauCeti.DyadicSqrtFive) = 1 := by
    simpa [hstar] using hδ
  refine ⟨starE, hstar, hH, δ, hδs, ?_⟩
  dsimp only
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hπ : TauCeti.IsUniformizer (K := ℚ_[2])
      (Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)) :=
    TauCeti.Padic.isUniformizer_natCast_self 2
  have hq : (Nat.card 𝓀[ℚ_[2]] : ℂ) = 2 := by rw [Padic.natCard_residueField]; norm_num
  have h := sphericalSiegelSection_inert_u11_cartan σ hσ hstar χ₀ s hπ 1 δ hδs
  simpa [hq] using h

end Witnesses

end UnitaryDoubling
