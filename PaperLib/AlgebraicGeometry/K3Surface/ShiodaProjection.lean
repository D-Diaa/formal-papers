module

public import PaperLib.LinearAlgebra.IntegralLattice.Primitive
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic

/-!
# Shioda Orthogonal Projections, Mordell–Weil Lattices, and Discriminant Identities

For a negative-definite integral lattice `W : IntegralLattice V` and a submodule
`R₀ : Submodule ℤ W`, Shioda's orthogonal projection splits the ambient rational vector space `V`
into `W.ambientSpan R₀` and `PaperLib.IntegralLattice.ambientOrthogonal W R₀`, inducing the
narrow and full Mordell–Weil lattices, Shioda's rational height pairing, the local inverse-Gram
correction formula, and Shioda's determinant–torsion–regulator identity.

## Main definitions
* `PaperLib.IntegralLattice.ambientOrthogonal`
* `PaperLib.IntegralLattice.primitiveSaturation`
* `PaperLib.IntegralLattice.saturationQuotient`
* `PaperLib.IntegralLattice.saturationIndex`
* `PaperLib.IntegralLattice.essentialSubmodule`
* `PaperLib.IntegralLattice.narrowMordellWeilLattice`
* `PaperLib.IntegralLattice.essentialAmbientSubmodule`
* `PaperLib.IntegralLattice.essentialEquivAmbient`
* `PaperLib.IntegralLattice.fibreRatProj`
* `PaperLib.IntegralLattice.shiodaRatProj`
* `PaperLib.IntegralLattice.shiodaAmbientProj`
* `PaperLib.IntegralLattice.projectedMordellWeilSubmodule`
* `PaperLib.IntegralLattice.shiodaHeightPairing`
* `PaperLib.IntegralLattice.shiodaHeight`
* `PaperLib.IntegralLattice.quotientPrimitiveSaturationEquiv`
* `PaperLib.IntegralLattice.essentialAmbientLattice`
* `PaperLib.IntegralLattice.narrowMordellWeilIsometryEssentialAmbient`
* `PaperLib.IntegralLattice.gluingIndex`
* `PaperLib.IntegralLattice.quotientGluedEquiv`
* `PaperLib.IntegralLattice.mordellWeilRegulator`

## Main results
* `PaperLib.IntegralLattice.isCompl_ambientSpan_ambientOrthogonal`
* `PaperLib.IntegralLattice.finrank_eq_add_finrank_narrowMordellWeilLattice`
* `PaperLib.IntegralLattice.neg_form_eq_add_shiodaHeightPairing`
* `PaperLib.IntegralLattice.projectedMordellWeilSubmodule_eq_dualSubmodule_of_isUnimodular`
* `PaperLib.IntegralLattice.fibreRatProj_eq_sum_inv_gram`
* `PaperLib.IntegralLattice.shiodaHeight_eq_sub_dotProduct_inv_gram`
* `PaperLib.IntegralLattice.mordellWeilRegulator_eq_abs_det_shiodaHeightPairing`
* `PaperLib.IntegralLattice.discriminant_mul_gluingIndex_sq`
* `PaperLib.IntegralLattice.discriminant_restrict_eq_mul_saturationIndex_sq`
* `PaperLib.IntegralLattice.discriminant_mul_saturationIndex_sq_eq_regulator_mul`

## References
* T. Shioda, *On the Mordell–Weil Lattices*, Comment. Math. Univ. St. Paul. (1990).
* K. Oguiso and T. Shioda, *The Mordell–Weil Lattice of a Rational Elliptic Surface*,
  Comment. Math. Univ. St. Paul. (1991).
* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*,
  Math. USSR-Izv. (1980), DOI: `10.1070/im1980v014n01abeh001060`.
* W. P. Barth, K. Hulek, C. A. M. Peters, and A. Van de Ven, *Compact Complex Surfaces*,
  Springer-Verlag, Berlin (2004), DOI: `10.1007/978-3-642-57739-0`.
* D. Huybrechts, *Lectures on K3 Surfaces*, Cambridge University Press (2016),
  DOI: `10.1017/cbo9781316594193`.

## Tags
Shioda projection, Mordell-Weil lattice, K3 surface, integral lattice, height pairing, regulator
-/

public section

namespace PaperLib.IntegralLattice

open Module TensorProduct Matrix TauCeti TauCeti.IntegralLattice

section SubspacesAndSaturation
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
/-- Rational orthogonal complement $V_{\mathrm{MW}} = (V_{\mathrm{fib}})^\perp \subseteq V$. -/
@[expose]
def ambientOrthogonal (L : IntegralLattice V) (R₀ : Submodule ℤ L) : Submodule ℚ V :=
  L.form.orthogonal (L.ambientSpan R₀)

/-- Definitional equality for `ambientOrthogonal L R₀`. -/
theorem ambientOrthogonal_def (L : IntegralLattice V) (R₀ : Submodule ℤ L) :
    ambientOrthogonal L R₀ = L.form.orthogonal (L.ambientSpan R₀) := rfl

/-- Membership characterization of `ambientOrthogonal L R₀` via vanishing `L.form` pairings with
all `r ∈ R₀`. -/
@[grind =] theorem mem_ambientOrthogonal_iff (L : IntegralLattice V) (R₀ : Submodule ℤ L)
    (v : V) : v ∈ ambientOrthogonal L R₀ ↔ ∀ r : L, r ∈ R₀ → L.form v (r : V) = 0 := by
  rw [ambientOrthogonal, ambientSpan_def, LinearMap.BilinForm.orthogonal,
    Submodule.mem_orthogonalBilin_span]; refine ⟨fun hv r hr ↦ ?_, ?_⟩
  · rw [L.isSymm.eq]; exact hv ⟨r, hr, rfl⟩
  · rintro hv _ ⟨r, hr, rfl⟩; rw [L.isSymm.eq]; exact hv r hr

/-- Negating `L` leaves `ambientOrthogonal L R₀` unchanged. -/
@[simp, grind =] theorem ambientOrthogonal_neg (L : IntegralLattice V) (R₀ : Submodule ℤ L) :
    ambientOrthogonal (-L) R₀ = ambientOrthogonal L R₀ := by
  ext v; simp only [mem_ambientOrthogonal_iff, neg_form, LinearMap.neg_apply, neg_eq_zero]; rfl

/-- Primitive saturation $\overline{R_0} = \{x \in L \mid (x : V) \in V_{\mathrm{fib}}\}$. -/
@[expose]
def primitiveSaturation (L : IntegralLattice V) (R₀ : Submodule ℤ L) : Submodule ℤ L :=
  (L.ambientSpan R₀).restrictScalars ℤ |>.comap L.carrier.subtype

/-- Definitional equality for `primitiveSaturation L R₀`. -/
theorem primitiveSaturation_def (L : IntegralLattice V) (R₀ : Submodule ℤ L) :
    primitiveSaturation L R₀ = ((L.ambientSpan R₀).restrictScalars ℤ).comap L.carrier.subtype := rfl

/-- Membership in `primitiveSaturation L R₀` as `(x : V) ∈ L.ambientSpan R₀`. -/
@[simp, grind =] theorem mem_primitiveSaturation_coe_iff (L : IntegralLattice V)
    (R₀ : Submodule ℤ L) (x : L) :
    x ∈ primitiveSaturation L R₀ ↔ (x : V) ∈ L.ambientSpan R₀ := Iff.rfl

/-- Containment $R_0 \subseteq \overline{R_0}$ in the primitive saturation. -/
theorem le_primitiveSaturation (L : IntegralLattice V) (R₀ : Submodule ℤ L) :
    R₀ ≤ primitiveSaturation L R₀ := fun _ hx ↦ L.coe_mem_ambientSpan hx

/-- Rational span invariance `L.ambientSpan (primitiveSaturation L R₀) = L.ambientSpan R₀`. -/
@[simp, grind =] theorem ambientSpan_primitiveSaturation (L : IntegralLattice V)
    (R₀ : Submodule ℤ L) : L.ambientSpan (primitiveSaturation L R₀) = L.ambientSpan R₀ := by
  refine le_antisymm ?_ (L.ambientSpan_mono (le_primitiveSaturation L R₀))
  rw [ambientSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩; exact hx

/-- Idempotence of primitive saturation. -/
@[simp, grind =] theorem primitiveSaturation_idem (L : IntegralLattice V) (R₀ : Submodule ℤ L) :
    primitiveSaturation L (primitiveSaturation L R₀) = primitiveSaturation L R₀ := by
  ext x; simp only [mem_primitiveSaturation_coe_iff, ambientSpan_primitiveSaturation]

/-- Characterization $x \in \overline{R_0} \iff \exists n \ne 0,\, n \cdot x \in R_0$. -/
theorem mem_primitiveSaturation_iff (L : IntegralLattice V) (R₀ : Submodule ℤ L) (x : L) :
    x ∈ primitiveSaturation L R₀ ↔ ∃ n : ℕ, n ≠ 0 ∧ (n : ℤ) • x ∈ R₀ := by
  rw [mem_primitiveSaturation_coe_iff, ambientSpan_def,
    IsLocalization.mem_span_iff (nonZeroDivisors ℤ), Submodule.span_eq]; constructor
  · rintro ⟨_, ⟨r, hr, hry⟩, z, hxy⟩
    have h1 : (z : ℤ) • IsLocalization.mk' ℚ 1 z = 1 := by
      rw [IsLocalization.smul_mk'_one, IsLocalization.mk'_self]
    have hzx : (z : ℤ) • x = r := Subtype.ext <| by
      change (z : ℤ) • (x : V) = (r : V); rw [hxy, ← smul_assoc, h1, one_smul, ← hry]; rfl
    refine ⟨(z : ℤ).natAbs, Int.natAbs_ne_zero.mpr (nonZeroDivisors.coe_ne_zero z), ?_⟩
    rcases Int.natAbs_eq (z : ℤ) with h | h
    · exact h ▸ hzx ▸ hr
    · rw [show ((z : ℤ).natAbs : ℤ) = -(z : ℤ) by omega, neg_smul, hzx]; exact R₀.neg_mem hr
  · rintro ⟨n, hn, hnx⟩
    let z : nonZeroDivisors ℤ :=
      ⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hn)⟩
    refine ⟨(((n : ℤ) • x : L) : V), ⟨(n : ℤ) • x, hnx, rfl⟩, z, ?_⟩
    apply smul_right_injective V (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)
    have h1 : (z : ℤ) • IsLocalization.mk' ℚ 1 z = 1 := by
      rw [IsLocalization.smul_mk'_one, IsLocalization.mk'_self]
    dsimp only; rw [← Int.cast_natCast (R := ℚ) n, Int.cast_smul_eq_zsmul ℚ (n : ℤ) (x : V),
      Int.cast_smul_eq_zsmul ℚ (n : ℤ), ← smul_assoc]
    change (n : ℤ) • (x : V) = ((z : ℤ) • IsLocalization.mk' ℚ 1 z) • ((n : ℤ) • (x : V))
    rw [h1, one_smul]

/-- Finite abelian saturation quotient $T(L, R_0) = \overline{R_0} / R_0$. -/
abbrev saturationQuotient (L : IntegralLattice V) (R₀ : Submodule ℤ L) : Type _ :=
  primitiveSaturation L R₀ ⧸ R₀.submoduleOf (primitiveSaturation L R₀)

/-- Finiteness of the saturation quotient $T(L, R_0) = \overline{R_0} / R_0$. -/
instance instFiniteSaturationQuotient (L : IntegralLattice V) (R₀ : Submodule ℤ L) :
    Finite (saturationQuotient L R₀) := Submodule.finiteQuotientOfFreeOfRankEq _ <| by
  rw [(Submodule.submoduleOfEquivOfLe (le_primitiveSaturation L R₀)).finrank_eq,
    ← L.finrank_ambientSpan_eq_finrank R₀, ← L.finrank_ambientSpan_eq_finrank,
    ambientSpan_primitiveSaturation L R₀]

/-- Saturation index $\tau = [\overline{R_0} : R_0] = |T(L, R_0)| \ge 1$. -/
@[expose]
noncomputable def saturationIndex (L : IntegralLattice V) (R₀ : Submodule ℤ L) : ℕ :=
  Nat.card (saturationQuotient L R₀)

/-- Definitional equality for `saturationIndex L R₀`. -/
theorem saturationIndex_def (L : IntegralLattice V) (R₀ : Submodule ℤ L) :
    saturationIndex L R₀ = Nat.card (saturationQuotient L R₀) := rfl

/-- Positivity of the saturation index $\tau \ge 1$. -/
theorem saturationIndex_pos (L : IntegralLattice V) (R₀ : Submodule ℤ L) :
    0 < saturationIndex L R₀ := Nat.card_pos

/-- Essential orthogonal submodule $R_0^\perp \subseteq L$ with respect to `L.integralForm`. -/
@[expose]
noncomputable def essentialSubmodule (L : IntegralLattice V) (R₀ : Submodule ℤ L) :
    Submodule ℤ L := L.integralForm.orthogonal R₀

/-- Definitional equality for `essentialSubmodule L R₀`. -/
theorem essentialSubmodule_def (L : IntegralLattice V) (R₀ : Submodule ℤ L) :
    essentialSubmodule L R₀ = L.integralForm.orthogonal R₀ := rfl

/-- Characterization $x \in R_0^\perp \iff (x : V) \in V_{\mathrm{MW}}$. -/
@[simp, grind =] theorem mem_essentialSubmodule_iff_mem_ambientOrthogonal (L : IntegralLattice V)
    (R₀ : Submodule ℤ L) (x : L) :
    x ∈ essentialSubmodule L R₀ ↔ (x : V) ∈ ambientOrthogonal L R₀ := by
  rw [essentialSubmodule, LinearMap.BilinForm.mem_orthogonal_iff, mem_ambientOrthogonal_iff]
  refine ⟨fun hx r hr ↦ ?_, fun hx r hr ↦ Int.cast_injective (α := ℚ) ?_⟩
  · have hcast : (L.integralForm r x : ℚ) = L.form (r : V) (x : V) := L.integralForm_cast r x
    rw [hx r hr, Int.cast_zero] at hcast; rw [L.isSymm.eq]; exact hcast.symm
  · rw [L.integralForm_cast, L.isSymm.eq, hx r hr, Int.cast_zero]

/-- Negating the form of an integral lattice leaves `essentialSubmodule` unchanged. -/
@[simp, grind =] theorem essentialSubmodule_neg (W : IntegralLattice V) (R₀ : Submodule ℤ W) :
    essentialSubmodule (-W) R₀ = essentialSubmodule W R₀ := by
  ext x; rw [mem_essentialSubmodule_iff_mem_ambientOrthogonal,
    mem_essentialSubmodule_iff_mem_ambientOrthogonal, ambientOrthogonal_neg]

/-- Saturating `R₀` leaves `essentialSubmodule L R₀` unchanged. -/
@[simp, grind =] theorem essentialSubmodule_primitiveSaturation (L : IntegralLattice V)
    (R₀ : Submodule ℤ L) :
    essentialSubmodule L (primitiveSaturation L R₀) = essentialSubmodule L R₀ := by
  ext x; simp only [mem_essentialSubmodule_iff_mem_ambientOrthogonal, ambientOrthogonal,
    ambientSpan_primitiveSaturation]

/-- Narrow Mordell–Weil lattice $L_{\mathrm{MW}}^0(W, R_0) = (-W)|_{R_0^\perp}$. -/
@[expose]
noncomputable def narrowMordellWeilLattice (W : IntegralLattice V) (R₀ : Submodule ℤ W) :
    IntegralLattice (ℚ ⊗[ℤ] essentialSubmodule W R₀) := (-W).restrict (essentialSubmodule W R₀)

/-- Definitional equality for `narrowMordellWeilLattice W R₀`. -/
theorem narrowMordellWeilLattice_def (W : IntegralLattice V) (R₀ : Submodule ℤ W) :
    narrowMordellWeilLattice W R₀ = (-W).restrict (essentialSubmodule W R₀) := rfl
end SubspacesAndSaturation
section ShiodaProjection
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
/-- For negative-definite `W`, `(-W).restrict R₀` is positive definite. -/
theorem isPosDef_neg_restrict {W : IntegralLattice V} (hW : W.IsNegDef) (R₀ : Submodule ℤ W) :
    ((-W).restrict R₀).IsPosDef := by
  rw [((-W).restrict R₀).isPosDef_iff]; intro z hz
  simpa only [(-W).form_restrictMap R₀ z z] using
    (-W).isPosDef_iff.mp (W.isPosDef_neg_iff.mpr hW) ((-W).restrictMap R₀ z)
      fun h0 ↦ hz ((-W).restrictMap_injective R₀ (by rw [h0, map_zero]))

/-- For negative-definite `W`, `narrowMordellWeilLattice W R₀` is positive definite. -/
theorem isPosDef_narrowMordellWeilLattice {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : (narrowMordellWeilLattice W R₀).IsPosDef :=
  isPosDef_neg_restrict hW (essentialSubmodule W R₀)

/-- When `W` is even, `(-W).restrict R₀` is even. -/
theorem isEven_neg_restrict {W : IntegralLattice V} (hWev : W.IsEven) (R₀ : Submodule ℤ W) :
    ((-W).restrict R₀).IsEven :=
  ((-W).isEven_restrict_iff R₀).mpr fun s ↦ ((-W).even_integralNorm_iff (s : (-W).carrier)).mpr
    (((W.isEven_neg_iff).mpr hWev).exists_norm_eq_two_mul (s : (-W).carrier))

/-- When `W` is even, `narrowMordellWeilLattice W R₀` is even. -/
theorem isEven_narrowMordellWeilLattice {W : IntegralLattice V} (hWev : W.IsEven)
    (R₀ : Submodule ℤ W) : (narrowMordellWeilLattice W R₀).IsEven :=
  isEven_neg_restrict hWev (essentialSubmodule W R₀)

/-- Orthogonal direct-sum decomposition $V = V_{\mathrm{fib}} \oplus V_{\mathrm{MW}}$ for `W`. -/
theorem isCompl_ambientSpan_ambientOrthogonal {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : IsCompl (W.ambientSpan R₀) (ambientOrthogonal W R₀) := by
  have := W.finiteDimensional; have hpos := (-W).isPosDef_iff.mp (W.isPosDef_neg_iff.mpr hW)
  refine W.form.isCompl_orthogonal_of_restrict_nondegenerate W.isSymm.isRefl
    (W.form.nondegenerate_restrict_of_disjoint_orthogonal W.isSymm.isRefl ?_)
  rw [Submodule.disjoint_def]; intro x hx hx'; by_contra hne; have hlt := hpos x hne
  rw [neg_form, LinearMap.neg_apply, LinearMap.neg_apply,
    (LinearMap.BilinForm.mem_orthogonal_iff.mp hx') x hx, neg_zero] at hlt; exact lt_irrefl 0 hlt

/-- Disjointness $\overline{R_0} \cap R_0^\perp = \{0\}$ for negative-definite `W`. -/
theorem primitiveSaturation_inf_essentialSubmodule_eq_bot {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : primitiveSaturation W R₀ ⊓ essentialSubmodule W R₀ = ⊥ := by
  rw [eq_bot_iff]; intro x hx; exact (Submodule.mem_bot ℤ).mpr <| Subtype.ext <|
    Submodule.disjoint_def.mp (isCompl_ambientSpan_ambientOrthogonal hW R₀).disjoint (x : V) hx.1
      ((mem_essentialSubmodule_iff_mem_ambientOrthogonal W R₀ x).mp hx.2)

/-- Disjointness $R_0 \cap R_0^\perp = \{0\}$ for negative-definite `W`. -/
theorem inf_essentialSubmodule_eq_bot {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : R₀ ⊓ essentialSubmodule W R₀ = ⊥ :=
  eq_bot_iff.mpr <| (inf_le_inf_right _ (le_primitiveSaturation W R₀)).trans
    (primitiveSaturation_inf_essentialSubmodule_eq_bot hW R₀).le

/-- Ambient essential submodule $M_{\mathrm{ess}} = W \cap V_{\mathrm{MW}}$. -/
@[expose]
def essentialAmbientSubmodule (W : IntegralLattice V) (R₀ : Submodule ℤ W) :
    Submodule ℤ (ambientOrthogonal W R₀) :=
  W.carrier.comap ((ambientOrthogonal W R₀).subtype.restrictScalars ℤ)

/-- Definitional equality for `essentialAmbientSubmodule W R₀`. -/
theorem essentialAmbientSubmodule_def (W : IntegralLattice V) (R₀ : Submodule ℤ W) :
    essentialAmbientSubmodule W R₀ =
      W.carrier.comap ((ambientOrthogonal W R₀).subtype.restrictScalars ℤ) := rfl

/-- Membership in `essentialAmbientSubmodule W R₀` as `(z : V) ∈ W.carrier`. -/
@[simp, grind =] theorem mem_essentialAmbientSubmodule_iff (W : IntegralLattice V)
    (R₀ : Submodule ℤ W) (z : ambientOrthogonal W R₀) :
    z ∈ essentialAmbientSubmodule W R₀ ↔ (z : V) ∈ W.carrier := Iff.rfl

/-- Canonical `ℤ`-linear equivalence `essentialSubmodule ≃ₗ[ℤ] essentialAmbientSubmodule`. -/
noncomputable def essentialEquivAmbient (W : IntegralLattice V)
    (R₀ : Submodule ℤ W) : essentialSubmodule W R₀ ≃ₗ[ℤ] essentialAmbientSubmodule W R₀ where
  toFun e := ⟨⟨(e : V), (mem_essentialSubmodule_iff_mem_ambientOrthogonal W R₀ e).mp e.2⟩, e.1.2⟩
  invFun z := ⟨⟨(z.1 : V), z.2⟩,
    (mem_essentialSubmodule_iff_mem_ambientOrthogonal W R₀ ⟨(z.1 : V), z.2⟩).mpr z.1.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- `essentialAmbientSubmodule W R₀` is a `ℤ`-lattice in `ambientOrthogonal W R₀`. -/
instance instIsLatticeEssentialAmbientSubmodule (W : IntegralLattice V)
    (R₀ : Submodule ℤ W) : (essentialAmbientSubmodule W R₀).IsLattice ℚ :=
  Submodule.IsLattice.of_fg ℚ
    (Module.Finite.iff_fg.mp (Module.Finite.equiv (essentialEquivAmbient W R₀)))

/-- `essentialAmbientSubmodule W R₀` is a full `ℤ`-lattice in `ambientOrthogonal W R₀`. -/
instance instIsFullLatticeEssentialAmbientSubmodule (W : IntegralLattice V)
    (R₀ : Submodule ℤ W) : (essentialAmbientSubmodule W R₀).IsFullLattice ℚ where
  toIsLattice := instIsLatticeEssentialAmbientSubmodule W R₀
  span_eq_top := by
    rw [eq_top_iff]; rintro ⟨v, hv⟩ -
    obtain ⟨n, hn, hnv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ W.carrier
      Submodule.IsFullLattice.span_eq_top v
    have hnv_orth : (n : ℤ) • v ∈ ambientOrthogonal W R₀ := by
      rw [← Int.cast_smul_eq_zsmul ℚ]; exact (ambientOrthogonal W R₀).smul_mem (n : ℚ) hv
    rw [show (⟨v, hv⟩ : ambientOrthogonal W R₀) = (n : ℚ)⁻¹ • ⟨(n : ℤ) • v, hnv_orth⟩ from
      Subtype.ext <| by change v = (n : ℚ)⁻¹ • ((n : ℤ) • v); rw [← Int.cast_smul_eq_zsmul ℚ,
        smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hn), one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hnv)

/-- Rank additivity $\mathrm{rank}_{\mathbb{Z}}(W) = \mathrm{rank}_{\mathbb{Z}}(R_0) +
\mathrm{rank}_{\mathbb{Z}}(L_{\mathrm{MW}}^0)$. -/
theorem finrank_eq_add_finrank_narrowMordellWeilLattice {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : Module.finrank ℤ W =
      Module.finrank ℤ R₀ + Module.finrank ℤ (narrowMordellWeilLattice W R₀) := by
  have := W.finiteDimensional
  have hEss : Module.finrank ℤ (narrowMordellWeilLattice W R₀) =
      Module.finrank ℚ (ambientOrthogonal W R₀) := by
    change Module.finrank ℤ ((-W).restrict (essentialSubmodule W R₀)) = _
    rw [← ((-W).restrictCarrierEquiv (essentialSubmodule W R₀)).finrank_eq]
    exact (essentialEquivAmbient W R₀).finrank_eq.trans
      (Submodule.finrank_eq_finrank ℚ _ Submodule.IsFullLattice.span_eq_top)
  rw [W.finrank_carrier, (Submodule.finrank_add_eq_of_isCompl
    (isCompl_ambientSpan_ambientOrthogonal hW R₀)).symm,
    W.finrank_ambientSpan_eq_finrank, hEss]

/-- Rational orthogonal projection $\pi_{\mathrm{fib}} \colon V \to V$ onto `W.ambientSpan R₀`. -/
@[expose]
noncomputable def fibreRatProj {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : V →ₗ[ℚ] V :=
  (W.ambientSpan R₀).projection (ambientOrthogonal W R₀)
    (isCompl_ambientSpan_ambientOrthogonal hW R₀)

/-- Definitional equality for `fibreRatProj hW R₀`. -/
theorem fibreRatProj_def {W : IntegralLattice V} (hW : W.IsNegDef) (R₀ : Submodule ℤ W) :
    fibreRatProj hW R₀ = (W.ambientSpan R₀).projection (ambientOrthogonal W R₀)
      (isCompl_ambientSpan_ambientOrthogonal hW R₀) := rfl

/-- Rational Shioda projection $\pi_{\mathrm{MW}} \colon V \to V$ onto $V_{\mathrm{MW}}$. -/
@[expose]
noncomputable def shiodaRatProj {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : V →ₗ[ℚ] V :=
  (ambientOrthogonal W R₀).projection (W.ambientSpan R₀)
    (isCompl_ambientSpan_ambientOrthogonal hW R₀).symm

/-- Definitional equality for `shiodaRatProj hW R₀`. -/
theorem shiodaRatProj_def {W : IntegralLattice V} (hW : W.IsNegDef) (R₀ : Submodule ℤ W) :
    shiodaRatProj hW R₀ = (ambientOrthogonal W R₀).projection (W.ambientSpan R₀)
      (isCompl_ambientSpan_ambientOrthogonal hW R₀).symm := rfl

/-- Codomain-restricted Shioda projection $\pi_{\mathrm{MW}} \colon V \to V_{\mathrm{MW}}$. -/
@[expose]
noncomputable def shiodaAmbientProj {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : V →ₗ[ℚ] ambientOrthogonal W R₀ :=
  (ambientOrthogonal W R₀).projectionOnto (W.ambientSpan R₀)
    (isCompl_ambientSpan_ambientOrthogonal hW R₀).symm

/-- Definitional equality for `shiodaAmbientProj hW R₀`. -/
theorem shiodaAmbientProj_def {W : IntegralLattice V} (hW : W.IsNegDef) (R₀ : Submodule ℤ W) :
    shiodaAmbientProj hW R₀ = (ambientOrthogonal W R₀).projectionOnto (W.ambientSpan R₀)
      (isCompl_ambientSpan_ambientOrthogonal hW R₀).symm := rfl

/-- Ambient coercion of `shiodaAmbientProj hW R₀ x` equals `shiodaRatProj hW R₀ x`. -/
@[simp, grind =] theorem coe_shiodaAmbientProj_apply {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (x : V) : (shiodaAmbientProj hW R₀ x : V) = shiodaRatProj hW R₀ x :=
  rfl

/-- Every fibre projection image lies in `W.ambientSpan R₀`. -/
@[simp] theorem fibreRatProj_mem_ambientSpan {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (x : V) : fibreRatProj hW R₀ x ∈ W.ambientSpan R₀ :=
  Submodule.projection_apply_mem (isCompl_ambientSpan_ambientOrthogonal hW R₀) x

/-- Every Shioda projection image lies in `ambientOrthogonal W R₀`. -/
theorem shiodaRatProj_mem_ambientOrthogonal {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (x : V) : shiodaRatProj hW R₀ x ∈ ambientOrthogonal W R₀ :=
  Submodule.projection_apply_mem (isCompl_ambientSpan_ambientOrthogonal hW R₀).symm x

/-- Idempotence of the rational fibre projection `fibreRatProj`. -/
@[simp, grind =] theorem fibreRatProj_idem {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (x : V) :
    fibreRatProj hW R₀ (fibreRatProj hW R₀ x) = fibreRatProj hW R₀ x := LinearMap.congr_fun
  (Submodule.isIdempotentElem_projection (isCompl_ambientSpan_ambientOrthogonal hW R₀)) x

/-- Idempotence of the rational Shioda projection `shiodaRatProj`. -/
@[simp, grind =] theorem shiodaRatProj_idem {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (x : V) :
    shiodaRatProj hW R₀ (shiodaRatProj hW R₀ x) = shiodaRatProj hW R₀ x := LinearMap.congr_fun
  (Submodule.isIdempotentElem_projection (isCompl_ambientSpan_ambientOrthogonal hW R₀).symm) x

/-- Sum of complementary rational projections `fibreRatProj + shiodaRatProj = LinearMap.id`. -/
theorem fibreRatProj_add_shiodaRatProj {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : fibreRatProj hW R₀ + shiodaRatProj hW R₀ = LinearMap.id :=
  Submodule.projection_add_projection_eq_id (isCompl_ambientSpan_ambientOrthogonal hW R₀)

/-- Pointwise decomposition `fibreRatProj x + shiodaRatProj x = x`. -/
theorem fibreRatProj_apply_add_shiodaRatProj_apply {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (x : V) : fibreRatProj hW R₀ x + shiodaRatProj hW R₀ x = x :=
  Submodule.projection_add_projection_eq_self (isCompl_ambientSpan_ambientOrthogonal hW R₀) x

/-- Kernel characterization $\pi_{\mathrm{MW}}(x) = 0 \iff x \in V_{\mathrm{fib}}$. -/
@[simp, grind =] theorem shiodaRatProj_eq_zero_iff_mem_ambientSpan {W : IntegralLattice V}
    (hW : W.IsNegDef) (R₀ : Submodule ℤ W) (x : V) :
    shiodaRatProj hW R₀ x = 0 ↔ x ∈ W.ambientSpan R₀ :=
  Submodule.projection_apply_eq_zero_iff (isCompl_ambientSpan_ambientOrthogonal hW R₀).symm

/-- Orthogonality of `fibreRatProj hW R₀ v` and `shiodaRatProj hW R₀ w` under `W.form`. -/
@[simp, grind =] theorem form_fibreRatProj_shiodaRatProj {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (v w : V) :
    W.form (fibreRatProj hW R₀ v) (shiodaRatProj hW R₀ w) = 0 :=
  (LinearMap.BilinForm.mem_orthogonal_iff.mp (shiodaRatProj_mem_ambientOrthogonal hW R₀ w))
    (fibreRatProj hW R₀ v) (fibreRatProj_mem_ambientSpan hW R₀ v)

/-- Projected full Mordell–Weil submodule $\Lambda_{\mathrm{MW}}(W, R_0) = \pi_{\mathrm{MW}}(W)$. -/
@[expose]
noncomputable def projectedMordellWeilSubmodule {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : Submodule ℤ (ambientOrthogonal W R₀) :=
  W.carrier.map ((shiodaAmbientProj hW R₀).restrictScalars ℤ)

/-- Definitional equality for `projectedMordellWeilSubmodule hW R₀`. -/
theorem projectedMordellWeilSubmodule_def {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : projectedMordellWeilSubmodule hW R₀ =
      W.carrier.map ((shiodaAmbientProj hW R₀).restrictScalars ℤ) := rfl

/-- Membership characterization of `projectedMordellWeilSubmodule hW R₀` as the image of
`W.carrier` under `shiodaAmbientProj hW R₀`. -/
@[grind =] theorem mem_projectedMordellWeilSubmodule_iff {W : IntegralLattice V}
    (hW : W.IsNegDef) (R₀ : Submodule ℤ W) (y : ambientOrthogonal W R₀) :
    y ∈ projectedMordellWeilSubmodule hW R₀ ↔
      ∃ x ∈ W.carrier, shiodaAmbientProj hW R₀ x = y := Submodule.mem_map

/-- `projectedMordellWeilSubmodule hW R₀` is a full `ℤ`-lattice in `ambientOrthogonal W R₀`. -/
instance instIsFullLatticeProjectedMordellWeilSubmodule {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : (projectedMordellWeilSubmodule hW R₀).IsFullLattice ℚ :=
  W.carrier.isFullLattice_map (shiodaAmbientProj hW R₀)
    (Submodule.projectionOnto_surjective (isCompl_ambientSpan_ambientOrthogonal hW R₀).symm)

/-- `projectedMordellWeilSubmodule hW R₀` is a `ℤ`-lattice in `ambientOrthogonal W R₀`. -/
instance instIsLatticeProjectedMordellWeilSubmodule {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : (projectedMordellWeilSubmodule hW R₀).IsLattice ℚ :=
  (instIsFullLatticeProjectedMordellWeilSubmodule hW R₀).toIsLattice

/-- Shioda's rational height bilinear form $\langle x, y \rangle_{\mathrm{Sh}}$. -/
@[expose]
noncomputable def shiodaHeightPairing {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : LinearMap.BilinForm ℚ V :=
  (-W).form.compl₁₂ (shiodaRatProj hW R₀) (shiodaRatProj hW R₀)

/-- Definitional equality for `shiodaHeightPairing hW R₀`. -/
theorem shiodaHeightPairing_def {W : IntegralLattice V} (hW : W.IsNegDef) (R₀ : Submodule ℤ W) :
    shiodaHeightPairing hW R₀ =
      (-W).form.compl₁₂ (shiodaRatProj hW R₀) (shiodaRatProj hW R₀) := rfl

/-- Evaluation formula for Shioda's rational height pairing `shiodaHeightPairing hW R₀ x y`. -/
@[simp, grind =] theorem shiodaHeightPairing_apply {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (x y : V) : shiodaHeightPairing hW R₀ x y =
      -W.form (shiodaRatProj hW R₀ x) (shiodaRatProj hW R₀ y) := by
  simp only [shiodaHeightPairing, LinearMap.compl₁₂_apply, neg_form, LinearMap.neg_apply]

/-- Shioda's canonical height $\hat{h}_{\mathrm{Sh}}(x) = \langle x, x \rangle_{\mathrm{Sh}}$. -/
@[expose]
noncomputable def shiodaHeight {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (x : V) : ℚ := shiodaHeightPairing hW R₀ x x

/-- Definitional equality for `shiodaHeight hW R₀ x`. -/
theorem shiodaHeight_def {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (x : V) : shiodaHeight hW R₀ x = shiodaHeightPairing hW R₀ x x := rfl

/-- Evaluation formula for Shioda's canonical height `shiodaHeight hW R₀ x`. -/
@[simp, grind =] theorem shiodaHeight_apply {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (x : V) :
    shiodaHeight hW R₀ x = -W.form (shiodaRatProj hW R₀ x) (shiodaRatProj hW R₀ x) :=
  shiodaHeightPairing_apply hW R₀ x x

/-- Pythagorean bilinear decomposition of `(-W).form` into fibre and Shioda components. -/
theorem neg_form_eq_add_shiodaHeightPairing {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (x y : V) : (-W).form x y =
      (-W).form (fibreRatProj hW R₀ x) (fibreRatProj hW R₀ y) +
        shiodaHeightPairing hW R₀ x y := by
  have h21 : W.form (shiodaRatProj hW R₀ x) (fibreRatProj hW R₀ y) = 0 := by
    rw [W.isSymm.eq]; exact form_fibreRatProj_shiodaRatProj hW R₀ y x
  conv_lhs => rw [← fibreRatProj_apply_add_shiodaRatProj_apply hW R₀ x,
    ← fibreRatProj_apply_add_shiodaRatProj_apply hW R₀ y]
  simp only [neg_form, map_add, LinearMap.add_apply, LinearMap.neg_apply,
    form_fibreRatProj_shiodaRatProj, h21, shiodaHeightPairing_apply]; ring

/-- Pythagorean height formula for Shioda's canonical height $\hat{h}_{\mathrm{Sh}}(x)$. -/
theorem shiodaHeight_eq_neg_form_sub_fibreRatProj {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (x : V) : shiodaHeight hW R₀ x =
      (-W).form x x - (-W).form (fibreRatProj hW R₀ x) (fibreRatProj hW R₀ x) := by
  rw [shiodaHeight_def, eq_sub_iff_add_eq', ← neg_form_eq_add_shiodaHeightPairing hW R₀ x x]

/-- Nonnegativity of Shioda's canonical height on $V$. -/
theorem shiodaHeight_nonneg {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (x : V) : 0 ≤ shiodaHeight hW R₀ x :=
  (-W).isPosSemidef_iff.mp (W.isPosDef_neg_iff.mpr hW).isPosSemidef (shiodaRatProj hW R₀ x)

/-- On $V$, Shioda's canonical height vanishes iff the Shioda projection vanishes. -/
theorem shiodaHeight_eq_zero_iff_shiodaRatProj_eq_zero {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (x : V) : shiodaHeight hW R₀ x = 0 ↔ shiodaRatProj hW R₀ x = 0 := by
  have hpos := (-W).isPosDef_iff.mp (W.isPosDef_neg_iff.mpr hW)
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp only [shiodaHeight_apply, h0, map_zero, neg_zero]⟩
  by_contra hne; exact (hpos _ hne).ne' h0

/-- For $x \in W$, Shioda's canonical height vanishes iff $x \in \overline{R_0}$. -/
theorem shiodaHeight_coe_eq_zero_iff_mem_primitiveSaturation {W : IntegralLattice V}
    (hW : W.IsNegDef) (R₀ : Submodule ℤ W) (x : W) :
    shiodaHeight hW R₀ (x : V) = 0 ↔ x ∈ primitiveSaturation W R₀ :=
  (shiodaHeight_eq_zero_iff_shiodaRatProj_eq_zero hW R₀ (x : V)).trans
    (shiodaRatProj_eq_zero_iff_mem_ambientSpan hW R₀ (x : V))

/-- Induced `ℤ`-linear equivalence $W / \overline{R_0} \simeq \Lambda_{\mathrm{MW}}(W, R_0)$. -/
noncomputable def quotientPrimitiveSaturationEquiv {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) :
    (W ⧸ primitiveSaturation W R₀) ≃ₗ[ℤ] projectedMordellWeilSubmodule hW R₀ :=
  let f : W →ₗ[ℤ] ambientOrthogonal W R₀ :=
    ((shiodaAmbientProj hW R₀).restrictScalars ℤ).comp W.carrier.subtype
  (Submodule.quotEquivOfEq _ _ (by
      ext x; simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        Submodule.subtype_apply, shiodaAmbientProj, Submodule.projectionOnto_apply_eq_zero_iff,
        mem_primitiveSaturation_coe_iff])).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ <| by
      rw [LinearMap.range_comp, Submodule.range_subtype]; rfl))

/-- Full integral lattice on $V_{\mathrm{MW}}$ with carrier `essentialAmbientSubmodule W R₀`. -/
noncomputable def essentialAmbientLattice (W : IntegralLattice V)
    (R₀ : Submodule ℤ W) : IntegralLattice (ambientOrthogonal W R₀) :=
  ofSubmodule (essentialAmbientSubmodule W R₀) ((-W).form.restrict (ambientOrthogonal W R₀))
    ((-W).isSymm.restrict (ambientOrthogonal W R₀)) fun x hx ↦ by
      rw [LinearMap.BilinForm.mem_dualSubmodule]; exact fun y hy ↦ (-W).form_mem_one ⟨x.1, hx⟩
        ⟨y.1, hy⟩

/-- Carrier submodule of `essentialAmbientLattice W R₀` equals `essentialAmbientSubmodule W R₀`. -/
@[simp, grind =] theorem essentialAmbientLattice_carrier (W : IntegralLattice V)
    (R₀ : Submodule ℤ W) :
    (essentialAmbientLattice W R₀).carrier = essentialAmbientSubmodule W R₀ :=
  ofSubmodule_carrier ..

/-- Bilinear form of `essentialAmbientLattice W R₀` equals
`(-W).form.restrict (ambientOrthogonal W R₀)`. -/
@[simp, grind =] theorem essentialAmbientLattice_form (W : IntegralLattice V) (R₀ : Submodule ℤ W) :
    (essentialAmbientLattice W R₀).form = (-W).form.restrict (ambientOrthogonal W R₀) :=
  ofSubmodule_form ..

/-- Canonical integral-lattice isometry `narrowMordellWeilLattice ≃ essentialAmbientLattice`. -/
noncomputable def narrowMordellWeilIsometryEssentialAmbient (W : IntegralLattice V)
    (R₀ : Submodule ℤ W) :
    Isometry (narrowMordellWeilLattice W R₀) (essentialAmbientLattice W R₀) :=
  let eqv : (-W).restrict (essentialSubmodule W R₀) ≃ₗ[ℤ] essentialAmbientLattice W R₀ :=
    (((-W).restrictCarrierEquiv (essentialSubmodule W R₀)).symm).trans
      ((essentialEquivAmbient W R₀).trans
        (LinearEquiv.ofEq _ _ (essentialAmbientLattice_carrier W R₀).symm))
  Isometry.ofCarrierEquiv eqv fun x y ↦ by
    obtain ⟨s, rfl⟩ := ((-W).restrictCarrierEquiv (essentialSubmodule W R₀)).surjective x
    obtain ⟨t, rfl⟩ := ((-W).restrictCarrierEquiv (essentialSubmodule W R₀)).surjective y
    have hcoe : ∀ u : essentialSubmodule W R₀,
        ((eqv (((-W).restrictCarrierEquiv (essentialSubmodule W R₀)) u) :
          ambientOrthogonal W R₀) : V) = ((u : W) : V) := fun u ↦ by
      rw [show eqv (((-W).restrictCarrierEquiv (essentialSubmodule W R₀)) u) =
        LinearEquiv.ofEq _ _ (essentialAmbientLattice_carrier W R₀).symm
          (essentialEquivAmbient W R₀ u) by
        dsimp only [eqv]; rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]; rfl]; rfl
    change (essentialAmbientLattice W R₀).integralForm (eqv _) (eqv _) =
      ((-W).restrict (essentialSubmodule W R₀)).integralForm _ _
    rw [integralForm_restrictCarrierEquiv]; apply Int.cast_injective (α := ℚ)
    rw [(essentialAmbientLattice W R₀).integralForm_cast, (-W).integralForm_cast,
      essentialAmbientLattice_form]
    change (-W).form ((eqv _ : ambientOrthogonal W R₀) : V) ((eqv _ : ambientOrthogonal W R₀) : V) =
      (-W).form ((s : W) : V) ((t : W) : V)
    rw [hcoe s, hcoe t]

/-- Pairing $\pi_{\mathrm{MW}}(x)$ against $z \in V_{\mathrm{MW}}$ recovers $B_{-W}(x, z)$. -/
theorem form_neg_shiodaRatProj_essential {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) (x : V) (z : ambientOrthogonal W R₀) :
    (-W).form (shiodaRatProj hW R₀ x) (z : V) = (-W).form x (z : V) := by
  have horth : W.form (fibreRatProj hW R₀ x) (z : V) = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff.mp z.2) _ (fibreRatProj_mem_ambientSpan hW R₀ x)
  conv_rhs => rw [← fibreRatProj_apply_add_shiodaRatProj_apply hW R₀ x]
  simp only [neg_form, map_add, LinearMap.add_apply, LinearMap.neg_apply, horth, neg_zero, zero_add]

/-- Lower half of the dual-lattice sandwich: $M_{\mathrm{ess}} \subseteq \Lambda_{\mathrm{MW}}$. -/
theorem essentialAmbientSubmodule_le_projectedMordellWeilSubmodule
    {W : IntegralLattice V} (hW : W.IsNegDef) (R₀ : Submodule ℤ W) :
    essentialAmbientSubmodule W R₀ ≤ projectedMordellWeilSubmodule hW R₀ := fun z hz ↦
  ⟨(z : V), hz,
    Submodule.projectionOnto_apply_left (isCompl_ambientSpan_ambientOrthogonal hW R₀).symm z⟩

/-- Upper half of the dual sandwich: $\Lambda_{\mathrm{MW}} \subseteq M_{\mathrm{ess}}^\vee$. -/
theorem projectedMordellWeilSubmodule_le_dualSubmodule
    {W : IntegralLattice V} (hW : W.IsNegDef) (R₀ : Submodule ℤ W) :
    projectedMordellWeilSubmodule hW R₀ ≤
      ((-W).form.restrict (ambientOrthogonal W R₀)).dualSubmodule
        (essentialAmbientSubmodule W R₀) := by
  rintro _ ⟨x, hx, rfl⟩; rw [LinearMap.BilinForm.mem_dualSubmodule]; intro z hz
  change (-W).form (shiodaRatProj hW R₀ x) (z : V) ∈ (1 : Submodule ℤ ℚ)
  rw [form_neg_shiodaRatProj_essential hW R₀ x z]; exact (-W).form_mem_one ⟨x, hx⟩ ⟨(z : V), hz⟩

/-- For unimodular `W`, $\Lambda_{\mathrm{MW}}(W, R_0)$ equals the dual of $M_{\mathrm{ess}}$. -/
theorem projectedMordellWeilSubmodule_eq_dualSubmodule_of_isUnimodular
    {W : IntegralLattice V} (hW : W.IsNegDef) (huni : W.IsUnimodular) (R₀ : Submodule ℤ W) :
    projectedMordellWeilSubmodule hW R₀ =
      ((-W).form.restrict (ambientOrthogonal W R₀)).dualSubmodule
        (essentialAmbientSubmodule W R₀) := by
  apply le_antisymm (projectedMordellWeilSubmodule_le_dualSubmodule hW R₀); intro y hy
  have hMuni : (-W).IsUnimodular := by
    rwa [isUnimodular_iff_discriminant_eq_one, discriminant_neg,
      ← isUnimodular_iff_discriminant_eq_one]
  let _ : (-W).IsNondegenerate := ⟨hMuni.nondegenerate⟩
  let E := essentialSubmodule W R₀
  have _ : Module.IsTorsionFree ℤ (W ⧸ E) :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun a q haq ↦ by
      induction q using Submodule.Quotient.induction_on with | _ x =>
      by_cases ha : a = 0
      · exact Or.inl ha
      · right; rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
          mem_essentialSubmodule_iff_mem_ambientOrthogonal] at haq
        rw [Submodule.Quotient.mk_eq_zero, mem_essentialSubmodule_iff_mem_ambientOrthogonal]
        have haq' : (a : ℚ) • (x : V) ∈ ambientOrthogonal W R₀ := by
          simpa only [Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul ℚ] using haq
        have ha0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
        simpa only [smul_smul, inv_mul_cancel₀ ha0, one_smul] using
          (ambientOrthogonal W R₀).smul_mem (a : ℚ)⁻¹ haq'
  have _ : Module.Free ℤ (W ⧸ E) := Module.free_of_finite_type_torsion_free'
  have _ : Module.Projective ℤ (W ⧸ E) := Module.Projective.of_free
  obtain ⟨s, hs⟩ := E.mkQ.exists_rightInverse_of_surjective E.range_mkQ
  let p : W →ₗ[ℤ] E := (LinearMap.id - s.comp E.mkQ).codRestrict E fun x ↦
    (Submodule.Quotient.mk_eq_zero E).mp <| by
      have hsx := LinearMap.congr_fun hs (E.mkQ x)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hsx
      rw [← Submodule.mkQ_apply, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
        LinearMap.comp_apply, hsx, sub_self]
  let B_orth : LinearMap.BilinForm ℚ (ambientOrthogonal W R₀) :=
    (-W).form.restrict (ambientOrthogonal W R₀)
  let e_ess := essentialEquivAmbient W R₀
  let φ_W : Module.Dual ℤ W :=
    (B_orth.dualSubmoduleToDual (essentialAmbientSubmodule W R₀) ⟨y, hy⟩).comp
      (e_ess.toLinearMap.comp p)
  let x : W := ((-W).integralPairingEquiv hMuni).symm φ_W
  have hBnd : B_orth.Nondegenerate := by
    dsimp only [B_orth]; rw [← essentialAmbientLattice_form W R₀]
    exact (((essentialAmbientLattice W R₀).isPosDef_iff_isPosSemidef_and_nondegenerate.mp
      ((narrowMordellWeilIsometryEssentialAmbient W R₀).isPosDef_iff.mp
        (isPosDef_narrowMordellWeilLattice hW R₀))).2)
  have hx_dual : shiodaAmbientProj hW R₀ (x : V) ∈
      B_orth.dualSubmodule (essentialAmbientSubmodule W R₀) :=
    projectedMordellWeilSubmodule_le_dualSubmodule hW R₀
      ((mem_projectedMordellWeilSubmodule_iff hW R₀ _).mpr ⟨(x : V), x.2, rfl⟩)
  let a₁ : ↥(B_orth.dualSubmodule (essentialAmbientSubmodule W R₀)) :=
    ⟨shiodaAmbientProj hW R₀ (x : V), hx_dual⟩
  refine ⟨(x : V), x.2, ?_⟩; change shiodaAmbientProj hW R₀ (x : V) = y
  refine congrArg Subtype.val
    (B_orth.dualSubmoduleToDual_injective hBnd (essentialAmbientSubmodule W R₀)
      Submodule.IsFullLattice.span_eq_top (a₁ := a₁) (a₂ := ⟨y, hy⟩) ?_)
  ext z; apply Int.cast_injective (α := ℚ); let e := e_ess.symm z
  have hmk0 : E.mkQ (e : W) = 0 := (Submodule.Quotient.mk_eq_zero E).mpr e.2
  have hp_e : p (e : W) = e := Subtype.ext <| by
    simp only [p, LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, hmk0, map_zero, sub_zero]
  have hpair : (-W).integralForm x e = φ_W e := by
    rw [← LinearMap.congr_fun ((-W).integralPairingEquiv_toLinearMap hMuni) x]
    exact LinearMap.congr_fun (((-W).integralPairingEquiv hMuni).apply_symm_apply φ_W) e
  have hspec : (LinearMap.BilinForm.dualSubmodulePairing (R := ℤ) B_orth
      (N := essentialAmbientSubmodule W R₀) a₁ z : ℚ) =
      B_orth (shiodaAmbientProj hW R₀ (x : V)) z := by
    simpa using LinearMap.BilinForm.dualSubmodulePairing_spec (R := ℤ) B_orth
      (N := essentialAmbientSubmodule W R₀) a₁ z
  rw [LinearMap.BilinForm.dualSubmoduleToDual_apply_apply, hspec,
    show B_orth (shiodaAmbientProj hW R₀ (x : V)) z = (-W).form x (z : V) from
      form_neg_shiodaRatProj_essential hW R₀ (x : V) z.1,
    show (z : V) = ((e : W) : V) by rw [← e_ess.apply_symm_apply z]; rfl,
    ← (-W).integralForm_cast x e, hpair]
  simp only [φ_W, e, LinearMap.comp_apply, LinearEquiv.coe_coe, hp_e, e_ess.apply_symm_apply z]
end ShiodaProjection
section InverseGramAndDiscriminant
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
/-- Nonvanishing determinant of the negated Gram matrix $C_{i j} = (-W).\mathrm{form}(b_i, b_j)$. -/
theorem det_gram_neg_ne_zero {W : IntegralLattice V} (hW : W.IsNegDef) {R₀ : Submodule ℤ W}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ R₀) :
    (Matrix.of fun i j ↦ (-W).form (b i : V) (b j : V)).det ≠ 0 := by
  let bR : Basis ι ℤ ((-W).restrict R₀) := b.map ((-W).restrictCarrierEquiv R₀)
  rw [show (Matrix.of fun i j ↦ (-W).form (b i : V) (b j : V)) =
      (((-W).restrict R₀).gramMatrix bR).map (Int.cast : ℤ → ℚ) by
    ext i j; simp only [Matrix.of_apply, Matrix.map_apply, gramMatrix_apply, bR, Basis.map_apply,
      integralForm_restrictCarrierEquiv, integralForm_cast], ← Int.cast_det, ← gramDet_def]
  exact Int.cast_ne_zero.mpr <| (((-W).restrict R₀).gramDet_ne_zero_iff bR).mpr
    ((((-W).restrict R₀).isPosDef_iff_isPosSemidef_and_nondegenerate.mp
      (isPosDef_neg_restrict hW R₀)).2)

/-- Invertibility of the negated Gram matrix $C_{i j} = (-W).\mathrm{form}(b_i, b_j)$ over `ℚ`. -/
theorem isUnit_gram_neg {W : IntegralLattice V} (hW : W.IsNegDef) {R₀ : Submodule ℤ W}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ R₀) :
    IsUnit (Matrix.of fun i j ↦ (-W).form (b i : V) (b j : V)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (det_gram_neg_ne_zero hW b).isUnit

/-- Explicit inverse-Gram formula for $\pi_{\mathrm{fib}}(x)$ in any `ℤ`-basis `b` of `R₀`. -/
theorem fibreRatProj_eq_sum_inv_gram {W : IntegralLattice V} (hW : W.IsNegDef)
    {R₀ : Submodule ℤ W} {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ R₀) (x : V) :
    let C : Matrix ι ι ℚ := Matrix.of fun i j ↦ (-W).form (b i : V) (b j : V)
    fibreRatProj hW R₀ x =
      ∑ i, ∑ j, C⁻¹ i j • ((-W).form x (b j : V)) • ((b i : W) : V) := by
  intro C; have hdet : IsUnit C.det := (det_gram_neg_ne_zero hW b).isUnit
  have hc := isCompl_ambientSpan_ambientOrthogonal hW R₀
  set v : V := ∑ i, ∑ j, C⁻¹ i j • ((-W).form x (b j : V)) • ((b i : W) : V)
  have hv_mem : v ∈ W.ambientSpan R₀ :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun _ _ ↦
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (W.coe_mem_ambientSpan (b i).2))
  have hv_pair : ∀ k : ι, (-W).form v ((b k : W) : V) = (-W).form x ((b k : W) : V) := fun k ↦ by
    simp only [v, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [show (∑ i, ∑ j, C⁻¹ i j * ((-W).form x (b j : V) * (-W).form (b i : V) (b k : V))) =
        ∑ j, (-W).form x (b j : V) * (C * C⁻¹) k j by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show C k i = (-W).form (b i : V) (b k : V) from (-W).isSymm.eq _ _]; ring]
    simp only [Matrix.mul_nonsing_inv C hdet, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hx_sub_orth : x - v ∈ ambientOrthogonal W R₀ := by
    rw [mem_ambientOrthogonal_iff]; intro r hr; let r' : R₀ := ⟨r, hr⟩
    rw [show (r : V) = ∑ k, (b.repr r' k) • ((b k : W) : V) by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        congrArg (fun z : R₀ ↦ ((z : W) : V)) (b.sum_repr r').symm, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hzero : (-W).form (x - v) ((b k : W) : V) = 0 := by
      rw [map_sub, LinearMap.sub_apply, hv_pair k, sub_self]
    rw [map_zsmul, show W.form (x - v) ((b k : W) : V) = 0 by
      simpa only [neg_form, LinearMap.neg_apply, neg_eq_zero] using hzero, smul_zero]
  have hproj_sub : fibreRatProj hW R₀ (x - v) = 0 :=
    Submodule.projection_apply_of_mem_right hc hx_sub_orth
  have hproj_v : fibreRatProj hW R₀ v = v := Submodule.projection_apply_of_mem_left hc hv_mem
  rwa [map_sub, hproj_v, sub_eq_zero] at hproj_sub

/-- Explicit inverse-Gram local height formula for $\hat{h}_{\mathrm{Sh}}(x)$. -/
theorem shiodaHeight_eq_sub_dotProduct_inv_gram {W : IntegralLattice V} (hW : W.IsNegDef)
    {R₀ : Submodule ℤ W} {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ R₀) (x : V) :
    let C : Matrix ι ι ℚ := Matrix.of fun i j ↦ (-W).form (b i : V) (b j : V)
    let u : ι → ℚ := fun i ↦ -W.form x (b i : V)
    shiodaHeight hW R₀ x = -W.form x x - u ⬝ᵥ (C⁻¹ *ᵥ u) := by
  intro C u; rw [shiodaHeight_eq_neg_form_sub_fibreRatProj hW R₀ x]
  have hfib : fibreRatProj hW R₀ x =
      ∑ i, ∑ j, C⁻¹ i j • ((-W).form x (b j : V)) • ((b i : W) : V) :=
    fibreRatProj_eq_sum_inv_gram hW b x
  have hproj_pair : ∀ i : ι, (-W).form (b i : V) (fibreRatProj hW R₀ x) = u i := fun i ↦ by
    have hsub : x - fibreRatProj hW R₀ x = shiodaRatProj hW R₀ x :=
      sub_eq_of_eq_add' (fibreRatProj_apply_add_shiodaRatProj_apply hW R₀ x).symm
    have horth : W.form (b i : V) (shiodaRatProj hW R₀ x) = 0 := by
      rw [W.isSymm.eq]; exact (mem_ambientOrthogonal_iff W R₀ _).mp
        (shiodaRatProj_mem_ambientOrthogonal hW R₀ x) (b i) (b i).2
    have hdiff : W.form (b i : V) x - W.form (b i : V) (fibreRatProj hW R₀ x) = 0 := by
      rw [← map_sub, hsub, horth]
    simp only [neg_form, LinearMap.neg_apply, u, sub_eq_zero.mp hdiff, W.isSymm.eq x (b i : V)]
  have hexp : (-W).form (∑ i, ∑ j, C⁻¹ i j • ((-W).form x (b j : V)) • ((b i : W) : V))
      (fibreRatProj hW R₀ x) = u ⬝ᵥ (C⁻¹ *ᵥ u) := by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hproj_pair]
    simp only [dotProduct, mulVec, neg_form, LinearMap.neg_apply, u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  rw [← hfib] at hexp; rw [hexp]; simp only [neg_form, LinearMap.neg_apply]

/-- Smooth-section height formula when `-W.form x x = 4 + 2 * k`. -/
theorem shiodaHeight_eq_four_add_two_mul_sub_dotProduct_inv_gram
    {W : IntegralLattice V} (hW : W.IsNegDef) {R₀ : Submodule ℤ W}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ R₀) {x : V} {k : ℚ}
    (hx : -W.form x x = 4 + 2 * k) :
    let C : Matrix ι ι ℚ := Matrix.of fun i j ↦ (-W).form (b i : V) (b j : V)
    let u : ι → ℚ := fun i ↦ -W.form x (b i : V)
    shiodaHeight hW R₀ x = 4 + 2 * k - u ⬝ᵥ (C⁻¹ *ᵥ u) := by
  simpa only [hx] using shiodaHeight_eq_sub_dotProduct_inv_gram hW b x

/-- Gluing index $\nu = [\Lambda_{\mathrm{MW}} : M_{\mathrm{ess}}] \ge 1$. -/
@[expose]
noncomputable def gluingIndex {W : IntegralLattice V} (hW : W.IsNegDef) (R₀ : Submodule ℤ W) : ℕ :=
  (essentialAmbientSubmodule W R₀).toAddSubgroup.relIndex
    (projectedMordellWeilSubmodule hW R₀).toAddSubgroup

/-- Definitional equality for `gluingIndex hW R₀`. -/
theorem gluingIndex_def {W : IntegralLattice V} (hW : W.IsNegDef) (R₀ : Submodule ℤ W) :
    gluingIndex hW R₀ = (essentialAmbientSubmodule W R₀).toAddSubgroup.relIndex
      (projectedMordellWeilSubmodule hW R₀).toAddSubgroup := rfl

/-- Strict positivity of the gluing index $\nu \ge 1$. -/
theorem gluingIndex_pos {W : IntegralLattice V} (hW : W.IsNegDef) (R₀ : Submodule ℤ W) :
    0 < gluingIndex hW R₀ := Nat.pos_of_ne_zero Submodule.IsFullLattice.relIndex_ne_zero

/-- Induced `ℤ`-linear equivalence $W / (\overline{R_0} + R_0^\perp) \simeq
\Lambda_{\mathrm{MW}} / M_{\mathrm{ess}}$. -/
noncomputable def quotientGluedEquiv {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) :
    (W ⧸ (primitiveSaturation W R₀ ⊔ essentialSubmodule W R₀)) ≃ₗ[ℤ]
      (projectedMordellWeilSubmodule hW R₀ ⧸
        (essentialAmbientSubmodule W R₀).submoduleOf (projectedMordellWeilSubmodule hW R₀)) :=
  let hc := isCompl_ambientSpan_ambientOrthogonal hW R₀
  let N := (essentialAmbientSubmodule W R₀).submoduleOf (projectedMordellWeilSubmodule hW R₀)
  let g := N.mkQ.comp ((((shiodaAmbientProj hW R₀).restrictScalars ℤ).comp
    W.carrier.subtype).codRestrict _ fun x ↦ ⟨(x : V), x.2, rfl⟩)
  have hg_surj : Function.Surjective g :=
    N.mkQ_surjective.comp fun ⟨_, ⟨y, hy, rfl⟩⟩ ↦ ⟨⟨y, hy⟩, rfl⟩
  have hker : LinearMap.ker g = primitiveSaturation W R₀ ⊔ essentialSubmodule W R₀ := by
    ext x; rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change ((shiodaAmbientProj hW R₀ (x : V) : ambientOrthogonal W R₀) : V) ∈ W.carrier ↔ _
    refine ⟨fun hx_mem ↦ ?_, fun hx_sup ↦ ?_⟩
    · let z : W := ⟨(shiodaAmbientProj hW R₀ (x : V) : V), hx_mem⟩
      have hsum := Submodule.projection_add_projection_eq_self hc (x : V)
      have hu_sat : x - z ∈ primitiveSaturation W R₀ := by
        change ((x - z : W) : V) ∈ W.ambientSpan R₀
        rw [show ((x - z : W) : V) = (W.ambientSpan R₀).projection _ hc (x : V) from
          sub_eq_of_eq_add' (by rw [add_comm]; exact hsum.symm)]
        exact Submodule.projection_apply_mem hc (x : V)
      rw [(sub_add_cancel x z).symm]; exact Submodule.add_mem_sup hu_sat
        ((mem_essentialSubmodule_iff_mem_ambientOrthogonal W R₀ z).mpr
          (shiodaAmbientProj hW R₀ (x : V)).2)
    · obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hx_sup
      have hu0 : shiodaAmbientProj hW R₀ (u : V) = 0 :=
        Submodule.projectionOnto_apply_of_mem_right hc.symm hu
      have hz_id : (shiodaAmbientProj hW R₀ (z : V) : V) = (z : V) :=
        Submodule.projection_apply_of_mem_left hc.symm
          ((mem_essentialSubmodule_iff_mem_ambientOrthogonal W R₀ z).mp hz)
      change (shiodaAmbientProj hW R₀ ((u : V) + (z : V)) : V) ∈ W.carrier
      rw [map_add, hu0, zero_add, hz_id]; exact z.2
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hg_surj)

/-- Equality $[\Lambda_{\mathrm{MW}} : M_{\mathrm{ess}}] = |W / (\overline{R_0} + R_0^\perp)|$. -/
theorem gluingIndex_eq_natCard_quotient_sup {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : gluingIndex hW R₀ =
      Nat.card (W ⧸ (primitiveSaturation W R₀ ⊔ essentialSubmodule W R₀)) := by
  rw [gluingIndex, AddSubgroup.relIndex, AddSubgroup.index_eq_card]
  exact (Nat.card_congr (AddSubgroup.quotientEquivOfEq
    (Submodule.toAddSubgroup_submoduleOf (essentialAmbientSubmodule W R₀)
      (projectedMordellWeilSubmodule hW R₀))).symm).trans
    (Nat.card_congr (quotientGluedEquiv hW R₀).symm.toEquiv)

/-- Rational Mordell–Weil regulator $\mathrm{Reg}_{\mathrm{MW}}(W, R_0) = \mathrm{disc} / \nu^2$. -/
@[expose]
noncomputable def mordellWeilRegulator {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : ℚ :=
  ((narrowMordellWeilLattice W R₀).discriminant : ℚ) / (gluingIndex hW R₀ : ℚ) ^ 2

/-- Definitional equality for `mordellWeilRegulator hW R₀`. -/
theorem mordellWeilRegulator_def {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : mordellWeilRegulator hW R₀ =
      ((narrowMordellWeilLattice W R₀).discriminant : ℚ) / (gluingIndex hW R₀ : ℚ) ^ 2 := rfl

/-- Strict positivity of the rational Mordell–Weil regulator. -/
theorem mordellWeilRegulator_pos {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : 0 < mordellWeilRegulator hW R₀ := by
  have hdisc := (narrowMordellWeilLattice W R₀).discriminant_pos_iff.mpr
    (((narrowMordellWeilLattice W R₀).isPosDef_iff_isPosSemidef_and_nondegenerate.mp
      (isPosDef_narrowMordellWeilLattice hW R₀)).2)
  have hnu := gluingIndex_pos hW R₀; rw [mordellWeilRegulator]; positivity

/-- Regulator equals $|\det \langle b_i, b_j \rangle_{\mathrm{Sh}}|$ for any `ℤ`-basis `bMW`. -/
theorem mordellWeilRegulator_eq_abs_det_shiodaHeightPairing {W : IntegralLattice V}
    (hW : W.IsNegDef) (R₀ : Submodule ℤ W) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bMW : Basis ι ℤ (projectedMordellWeilSubmodule hW R₀)) :
    mordellWeilRegulator hW R₀ =
      |(Matrix.of fun i j ↦ shiodaHeightPairing hW R₀ (bMW i : V) (bMW j : V)).det| := by
  classical
  have := Submodule.IsLattice.free ℚ (essentialAmbientSubmodule W R₀)
  have hc := (isCompl_ambientSpan_ambientOrthogonal hW R₀).symm
  let eMW := bMW.extendOfIsFullLattice ℚ
  let bEss : Basis ι ℤ (essentialAmbientSubmodule W R₀) :=
    (Module.Free.chooseBasis ℤ (essentialAmbientSubmodule W R₀)).reindex
      ((Module.Free.chooseBasis ℤ (essentialAmbientSubmodule W R₀)).extendOfIsFullLattice ℚ
        |>.indexEquiv eMW)
  let eEss := bEss.extendOfIsFullLattice ℚ; let B := (-W).form.restrict (ambientOrthogonal W R₀)
  let Less := essentialAmbientLattice W R₀
  let bEss' : Basis ι ℤ Less :=
    bEss.map (LinearEquiv.ofEq _ _ (essentialAmbientLattice_carrier W R₀).symm)
  have hidx : (gluingIndex hW R₀ : ℚ) = |eMW.det eEss| :=
    AddSubgroup.relIndex_eq_abs_det _ _
      ((Submodule.toAddSubgroup_le _ _).mpr
        (essentialAmbientSubmodule_le_projectedMordellWeilSubmodule hW R₀))
      eEss eMW bEss.toAddSubgroup_eq_closure_range_extendOfIsFullLattice
      bMW.toAddSubgroup_eq_closure_range_extendOfIsFullLattice
  have hdetEss : |(LinearMap.BilinForm.toMatrix eEss B).det| = (Less.discriminant : ℚ) := by
    rw [← show (Less.determinant : ℚ) = (LinearMap.BilinForm.toMatrix eEss B).det by
        rw [Less.determinant_eq_gramDet bEss', Less.intCast_gramDet bEss',
          show bEss'.extendOfIsFullLattice ℚ = eEss by
            ext i; rw [Basis.extendOfIsFullLattice_apply, Basis.extendOfIsFullLattice_apply]; rfl,
          essentialAmbientLattice_form],
      discriminant_def, Nat.cast_natAbs, Int.cast_abs]
  have habs : |eMW.det eEss| ^ 2 * |(LinearMap.BilinForm.toMatrix eMW B).det| =
      |(LinearMap.BilinForm.toMatrix eEss B).det| := by
    rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (b := eMW) eEss B,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, abs_mul, abs_mul, ← Basis.det_apply]
    ring
  have hpos : (gluingIndex hW R₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (gluingIndex_pos hW R₀).ne'
  rw [mordellWeilRegulator, (narrowMordellWeilIsometryEssentialAmbient W R₀).discriminant_eq,
    ← hdetEss, ← habs, ← hidx, show LinearMap.BilinForm.toMatrix eMW B =
      Matrix.of fun i j ↦ shiodaHeightPairing hW R₀ (bMW i : V) (bMW j : V) by
    ext i j; rw [LinearMap.BilinForm.toMatrix_apply, Matrix.of_apply,
      Basis.extendOfIsFullLattice_apply, Basis.extendOfIsFullLattice_apply]
    change (-W).form (bMW i : V) (bMW j : V) =
      (-W).form (shiodaRatProj hW R₀ (bMW i : V)) (shiodaRatProj hW R₀ (bMW j : V))
    have hi : shiodaRatProj hW R₀ (bMW i : V) = (bMW i : V) :=
      Submodule.projection_apply_of_mem_left hc (bMW i).1.2
    have hj : shiodaRatProj hW R₀ (bMW j : V) = (bMW j : V) :=
      Submodule.projection_apply_of_mem_left hc (bMW j).1.2
    rw [hi, hj]]; field_simp

private theorem discriminant_eq_mul_natCard_quotient_sq {U : Type*} [AddCommGroup U] [Module ℚ U]
    {L : IntegralLattice U} {M : IntegralLattice V} (S : Submodule ℤ M) [Finite (M ⧸ S)]
    (e : L ≃ₗ[ℤ] S) (hf : ∀ x y : L, L.integralForm x y = M.integralForm (e x : M) (e y : M)) :
    L.discriminant = M.discriminant * Nat.card (M ⧸ S) ^ 2 := by
  classical
  have hrk : Module.finrank ℤ S = Module.finrank ℤ M :=
    (Submodule.finiteQuotient_iff S).mp inferInstance; let bM := Module.Free.chooseBasis ℤ M
  let bS : Basis (Module.Free.ChooseBasisIndex ℤ M) ℤ S :=
    (Module.Free.chooseBasis ℤ S).reindex (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex,
        ← Module.finrank_eq_card_chooseBasisIndex, hrk]))
  let bL := bS.map e.symm; let f : L →ₗ[ℤ] M := S.subtype.comp e.toLinearMap
  rw [L.discriminant_eq_natAbs_gramDet bL, M.discriminant_eq_natAbs_gramDet bM, gramDet_def,
    gramDet_def, L.gramMatrix_eq_transpose_mul_gramMatrix_mul f hf bL bM, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, Int.natAbs_mul, Int.natAbs_mul,
    show (LinearMap.toMatrix bL bM f).det.natAbs = Nat.card (M ⧸ S) by
      rw [show LinearMap.toMatrix bL bM f = bM.toMatrix ((↑) ∘ bS) by
          ext i j; simp [f, bL, LinearMap.toMatrix_apply, Basis.toMatrix_apply],
        ← Basis.det_apply, Submodule.natAbs_det_basis_change bM S bS]]; ring

private noncomputable def supEquivOfInfEqBot {M : Type*} [AddCommGroup M]
    {S T : Submodule ℤ M} (h : S ⊓ T = ⊥) : (S × T) ≃ₗ[ℤ] ↥(S ⊔ T) :=
  ((Submodule.submoduleOfEquivOfLe (le_sup_left : S ≤ S ⊔ T)).symm.prodCongr
    (Submodule.submoduleOfEquivOfLe (le_sup_right : T ≤ S ⊔ T)).symm).trans
    (Submodule.prodEquivOfIsCompl _ _
      ⟨Submodule.disjoint_def.mpr fun x hxS hxT ↦ Subtype.ext <| (Submodule.mem_bot ℤ).mp
        (h ▸ (⟨hxS, hxT⟩ : (x : M) ∈ S ⊓ T)),
       codisjoint_iff.mpr <| by
        rw [← Submodule.submoduleOf_sup_of_le le_sup_left le_sup_right,
          Submodule.submoduleOf_self]⟩)

private theorem coe_supEquivOfInfEqBot {M : Type*} [AddCommGroup M] {S T : Submodule ℤ M}
    (h : S ⊓ T = ⊥) (p : S × T) : (supEquivOfInfEqBot h p : M) = (p.1 : M) + (p.2 : M) := by
  simp only [supEquivOfInfEqBot, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    Submodule.coe_prodEquivOfIsCompl', Submodule.coe_add, Submodule.submoduleOfEquivOfLe]; rfl

private noncomputable def orthogonalSumEquivSup (M : IntegralLattice V)
    {S T : Submodule ℤ M} (h : S ⊓ T = ⊥) :
    (M.restrict S).orthogonalSum (M.restrict T) ≃ₗ[ℤ] ↥(S ⊔ T) :=
  (orthogonalSumCarrierEquiv (M.restrict S) (M.restrict T)).trans
    ((((M.restrictCarrierEquiv S).symm.prodCongr
      (M.restrictCarrierEquiv T).symm)).trans (supEquivOfInfEqBot h))

private theorem integralForm_orthogonalSumEquivSup (M : IntegralLattice V)
    {S T : Submodule ℤ M} (h : S ⊓ T = ⊥) (horth : ∀ (s : S) (t : T), M.integralForm s t = 0)
    (x y : (M.restrict S).orthogonalSum (M.restrict T)) :
    ((M.restrict S).orthogonalSum (M.restrict T)).integralForm x y =
      M.integralForm (orthogonalSumEquivSup M h x : M) (orthogonalSumEquivSup M h y : M) := by
  have hcoe : ∀ z : (M.restrict S).orthogonalSum (M.restrict T), ∃ (z₁ : S) (z₂ : T),
      M.restrictCarrierEquiv S z₁ = orthogonalSumFst (M.restrict S) (M.restrict T) z ∧
      M.restrictCarrierEquiv T z₂ = orthogonalSumSnd (M.restrict S) (M.restrict T) z ∧
      (orthogonalSumEquivSup M h z : M) = (z₁ : M) + (z₂ : M) := fun z ↦ by
    obtain ⟨z₁, hz₁⟩ := (M.restrictCarrierEquiv S).surjective
      (orthogonalSumFst (M.restrict S) (M.restrict T) z)
    obtain ⟨z₂, hz₂⟩ := (M.restrictCarrierEquiv T).surjective
      (orthogonalSumSnd (M.restrict S) (M.restrict T) z)
    refine ⟨z₁, z₂, hz₁, hz₂, ?_⟩
    simp only [orthogonalSumEquivSup, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      ← orthogonalSumFst_apply (M.restrict S) (M.restrict T),
      ← orthogonalSumSnd_apply (M.restrict S) (M.restrict T), ← hz₁, ← hz₂,
      LinearEquiv.symm_apply_apply, coe_supEquivOfInfEqBot]
  obtain ⟨x₁, x₂, hx₁, hx₂, hx_coe⟩ := hcoe x; obtain ⟨y₁, y₂, hy₁, hy₂, hy_coe⟩ := hcoe y
  have h1 : (M.restrict S).integralForm (orthogonalSumFst (M.restrict S) (M.restrict T) x)
      (orthogonalSumFst (M.restrict S) (M.restrict T) y) = M.integralForm x₁ y₁ := by
    rw [← hx₁, ← hy₁, M.integralForm_restrictCarrierEquiv S]
  have h2 : (M.restrict T).integralForm (orthogonalSumSnd (M.restrict S) (M.restrict T) x)
      (orthogonalSumSnd (M.restrict S) (M.restrict T) y) = M.integralForm x₂ y₂ := by
    rw [← hx₂, ← hy₂, M.integralForm_restrictCarrierEquiv T]
  rw [integralForm_orthogonalSum (M.restrict S) (M.restrict T) x y, h1, h2, hx_coe, hy_coe]
  apply Int.cast_injective (α := ℚ); simp only [Int.cast_add, M.integralForm_cast]
  change _ = M.form ((x₁ : V) + (x₂ : V)) ((y₁ : V) + (y₂ : V))
  have h12 : M.form (x₁ : V) (y₂ : V) = 0 := by
    rw [← M.integralForm_cast, horth x₁ y₂, Int.cast_zero]
  have h21 : M.form (x₂ : V) (y₁ : V) = 0 := by
    rw [← M.integralForm_cast, M.isSymm_integralForm.eq, horth y₁ x₂, Int.cast_zero]
  simp only [map_add, LinearMap.add_apply, h12, h21, add_zero, zero_add]

/-- Gluing discriminant identity $\mathrm{disc}(W) \nu^2 =
\mathrm{disc}((-W)|_{\overline{R_0}}) \mathrm{disc}(L_{\mathrm{MW}}^0)$. -/
theorem discriminant_mul_gluingIndex_sq {W : IntegralLattice V} (hW : W.IsNegDef)
    (R₀ : Submodule ℤ W) : W.discriminant * (gluingIndex hW R₀) ^ 2 =
      ((-W).restrict (primitiveSaturation W R₀)).discriminant *
        (narrowMordellWeilLattice W R₀).discriminant := by
  have hbot := primitiveSaturation_inf_essentialSubmodule_eq_bot hW R₀
  have hEss_rk : Module.finrank ℤ (essentialSubmodule W R₀) =
      Module.finrank ℤ (narrowMordellWeilLattice W R₀) :=
    ((-W).restrictCarrierEquiv (essentialSubmodule W R₀)).finrank_eq
  have hsup_rk : Module.finrank ℤ ↥(primitiveSaturation W R₀ ⊔ essentialSubmodule W R₀) =
      Module.finrank ℤ W := by
    rw [← (supEquivOfInfEqBot hbot).finrank_eq, Module.finrank_prod,
      ← W.finrank_ambientSpan_eq_finrank, ambientSpan_primitiveSaturation W,
      W.finrank_ambientSpan_eq_finrank, hEss_rk,
      (finrank_eq_add_finrank_narrowMordellWeilLattice hW R₀).symm]
  let S_sup : Submodule ℤ (-W).carrier := primitiveSaturation W R₀ ⊔ essentialSubmodule W R₀
  have _ : Finite ((-W).carrier ⧸ S_sup) := Submodule.finiteQuotientOfFreeOfRankEq _ hsup_rk
  have horth : ∀ (s : primitiveSaturation W R₀) (e : essentialSubmodule W R₀),
      (-W).integralForm (s : (-W).carrier) (e : (-W).carrier) = 0 := fun s e ↦ by
    have he : (e : W) ∈ essentialSubmodule W (primitiveSaturation W R₀) := by
      rw [essentialSubmodule_primitiveSaturation W R₀]; exact e.2
    rw [integralForm_neg_apply, neg_eq_zero]
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp he) (s : W) s.2
  have hmain := discriminant_eq_mul_natCard_quotient_sq (M := -W) S_sup
    (orthogonalSumEquivSup (-W) hbot) (integralForm_orthogonalSumEquivSup (-W) hbot horth)
  rw [discriminant_orthogonalSum, discriminant_neg,
    show Nat.card ((-W).carrier ⧸ S_sup) = gluingIndex hW R₀ from
      (gluingIndex_eq_natCard_quotient_sup hW R₀).symm] at hmain
  exact hmain.symm

/-- Saturation scaling $\mathrm{disc}(L|_{R_0}) = \mathrm{disc}(L|_{\overline{R_0}}) \tau^2$. -/
theorem discriminant_restrict_eq_mul_saturationIndex_sq (L : IntegralLattice V)
    (R₀ : Submodule ℤ L) : (L.restrict R₀).discriminant =
      (L.restrict (primitiveSaturation L R₀)).discriminant * (saturationIndex L R₀) ^ 2 := by
  let P := primitiveSaturation L R₀; let S₀ := R₀.submoduleOf P; let Msat := L.restrict P
  let eSat := L.restrictCarrierEquiv P; let S_img : Submodule ℤ Msat := S₀.map eSat.toLinearMap
  let eqvQ : saturationQuotient L R₀ ≃ₗ[ℤ] (Msat ⧸ S_img) :=
    Submodule.Quotient.equiv S₀ S_img eSat rfl
  have _ : Finite (Msat ⧸ S_img) := Finite.of_equiv _ eqvQ.toEquiv
  let e₀ : L.restrict R₀ ≃ₗ[ℤ] S_img :=
    (L.restrictCarrierEquiv R₀).symm.trans
      ((Submodule.submoduleOfEquivOfLe (le_primitiveSaturation L R₀)).symm.trans
        (eSat.ofSubmodules S₀ S_img rfl))
  rw [discriminant_eq_mul_natCard_quotient_sq S_img e₀ (fun x y ↦ by
      obtain ⟨s, rfl⟩ := (L.restrictCarrierEquiv R₀).surjective x
      obtain ⟨t, rfl⟩ := (L.restrictCarrierEquiv R₀).surjective y
      have hmap : ∀ r : R₀, (e₀ (L.restrictCarrierEquiv R₀ r) : Msat) =
          eSat ⟨(r : L), le_primitiveSaturation L R₀ r.2⟩ := fun r ↦ by
        simp only [e₀, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
          LinearEquiv.ofSubmodules_apply]; rfl
      rw [hmap s, hmap t, L.integralForm_restrictCarrierEquiv,
        L.integralForm_restrictCarrierEquiv]),
    saturationIndex, Nat.card_congr eqvQ.toEquiv]

/-- Negated-frame scaling $\mathrm{disc}((-W)|_{R_0}) = \mathrm{disc} \cdot \tau^2$. -/
theorem discriminant_neg_restrict_eq_mul_saturationIndex_sq (W : IntegralLattice V)
    (R₀ : Submodule ℤ W) : ((-W).restrict R₀).discriminant =
      ((-W).restrict (primitiveSaturation W R₀)).discriminant * (saturationIndex W R₀) ^ 2 :=
  discriminant_restrict_eq_mul_saturationIndex_sq (-W) R₀

/-- Shioda's determinant-torsion-regulator identity $\mathrm{disc}(W) \tau^2 =
\mathrm{Reg}_{\mathrm{MW}}(W, R_0) \mathrm{disc}((-W)|_{R_0})$. -/
theorem discriminant_mul_saturationIndex_sq_eq_regulator_mul
    {W : IntegralLattice V} (hW : W.IsNegDef) (R₀ : Submodule ℤ W) :
    (W.discriminant : ℚ) * (saturationIndex W R₀ : ℚ) ^ 2 =
      mordellWeilRegulator hW R₀ * (((-W).restrict R₀).discriminant : ℚ) := by
  have h1 : (W.discriminant : ℚ) * (gluingIndex hW R₀ : ℚ) ^ 2 =
      (((-W).restrict (primitiveSaturation W R₀)).discriminant : ℚ) *
        ((narrowMordellWeilLattice W R₀).discriminant : ℚ) := by
    exact_mod_cast discriminant_mul_gluingIndex_sq hW R₀
  have hnu : (gluingIndex hW R₀ : ℚ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (gluingIndex_pos hW R₀).ne')
  rw [mordellWeilRegulator, show (((-W).restrict R₀).discriminant : ℚ) =
      (((-W).restrict (primitiveSaturation W R₀)).discriminant : ℚ) * (saturationIndex W R₀ : ℚ) ^ 2
    by exact_mod_cast discriminant_neg_restrict_eq_mul_saturationIndex_sq W R₀]
  apply mul_right_cancel₀ hnu
  calc (W.discriminant : ℚ) * (saturationIndex W R₀ : ℚ) ^ 2 * (gluingIndex hW R₀ : ℚ) ^ 2 =
      ((W.discriminant : ℚ) * (gluingIndex hW R₀ : ℚ) ^ 2) *
        (saturationIndex W R₀ : ℚ) ^ 2 := by ring
    _ = ((narrowMordellWeilLattice W R₀).discriminant : ℚ) / (gluingIndex hW R₀ : ℚ) ^ 2 *
          ((((-W).restrict (primitiveSaturation W R₀)).discriminant : ℚ) *
            (saturationIndex W R₀ : ℚ) ^ 2) * (gluingIndex hW R₀ : ℚ) ^ 2 := by
      rw [h1, div_mul_eq_mul_div, div_mul_cancel₀ _ hnu]; ring
end InverseGramAndDiscriminant
/-- Non-vacuity witness on $-A_2$: $\alpha_0 \ne 0$ has Shioda height `0`, $\alpha_1$ has height
`3 / 2 > 0`, and $2 \alpha_0$ yields a `Nontrivial` saturation quotient. -/
theorem exists_nontrivial_shiodaHeight_and_saturationQuotient :
    Nontrivial (Fin 2 → ℚ) ∧
      let W : IntegralLattice (Fin 2 → ℚ) := -typeARootLattice 2
      let hW : W.IsNegDef := (isNegDef_neg_iff _).mpr (isPosDef_typeARootLattice 2)
      let α₀ : W := typeASimpleRootBasis 2 0; let α₁ : W := typeASimpleRootBasis 2 1
      W.IsEven ∧ (α₀ : Fin 2 → ℚ) ≠ 0 ∧
        shiodaHeight hW (ℤ ∙ α₀) (α₀ : Fin 2 → ℚ) = 0 ∧
        shiodaHeight hW (ℤ ∙ α₀) (α₁ : Fin 2 → ℚ) = 3 / 2 ∧
        Nontrivial (saturationQuotient W (ℤ ∙ ((2 : ℤ) • α₀))) := by
  refine ⟨inferInstance, ?_⟩
  let W : IntegralLattice (Fin 2 → ℚ) := -typeARootLattice 2
  let hW : W.IsNegDef := (isNegDef_neg_iff _).mpr (isPosDef_typeARootLattice 2)
  let α₀ : W := typeASimpleRootBasis 2 0; let α₁ : W := typeASimpleRootBasis 2 1
  let R₀ : Submodule ℤ W := ℤ ∙ α₀; let R₂ : Submodule ℤ W := ℤ ∙ ((2 : ℤ) • α₀)
  have hα₀_ne : (α₀ : Fin 2 → ℚ) ≠ 0 := fun h0 ↦ by
    simpa only [α₀, coe_typeASimpleRootBasis_apply, typeASimpleRoot_apply, ↓reduceIte,
      Pi.zero_apply, one_ne_zero] using congrFun h0 0
  have hA : ((CartanMatrix.A 2 0 0 : ℤ) : ℚ) = 2 ∧ ((CartanMatrix.A 2 0 1 : ℤ) : ℚ) = -1 ∧
      ((CartanMatrix.A 2 1 0 : ℤ) : ℚ) = -1 ∧ ((CartanMatrix.A 2 1 1 : ℤ) : ℚ) = 2 := by decide
  let w : Fin 2 → ℚ := (1 / 2 : ℚ) • (α₀ : Fin 2 → ℚ) + (α₁ : Fin 2 → ℚ)
  have hw_orth : w ∈ ambientOrthogonal W R₀ := by
    rw [mem_ambientOrthogonal_iff]; intro r hr
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hr
    change W.form w (c • (α₀ : Fin 2 → ℚ)) = 0; rw [map_zsmul]
    suffices W.form w (α₀ : Fin 2 → ℚ) = 0 by rw [this, smul_zero]
    simp only [W, w, α₀, α₁, coe_typeASimpleRootBasis_apply, neg_form, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul,
      form_typeASimpleRoot_typeASimpleRoot, hA]; norm_num
  have hproj : shiodaRatProj hW R₀ (α₁ : Fin 2 → ℚ) = w := by
    rw [show (α₁ : Fin 2 → ℚ) = (-1 / 2 : ℚ) • (α₀ : Fin 2 → ℚ) + w by simp only [w]; module,
      map_add, map_smul, (shiodaRatProj_eq_zero_iff_mem_ambientSpan hW R₀ _).mpr
        (W.coe_mem_ambientSpan (Submodule.mem_span_singleton_self α₀)), smul_zero, zero_add]
    exact Submodule.projection_apply_of_mem_left
      (isCompl_ambientSpan_ambientOrthogonal hW R₀).symm hw_orth
  have hmem_sat : α₀ ∈ primitiveSaturation W R₂ :=
    (mem_primitiveSaturation_iff W R₂ α₀).mpr
      ⟨2, by decide, Submodule.mem_span_singleton_self ((2 : ℤ) • α₀)⟩
  refine ⟨(isEven_neg_iff _).mpr (isEven_typeARootLattice 2), hα₀_ne,
    (shiodaHeight_coe_eq_zero_iff_mem_primitiveSaturation hW R₀ α₀).mpr
      (le_primitiveSaturation W R₀ (Submodule.mem_span_singleton_self α₀)), by
      rw [shiodaHeight_apply, hproj]
      simp only [W, w, α₀, α₁, coe_typeASimpleRootBasis_apply, neg_form, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul,
        form_typeASimpleRoot_typeASimpleRoot, hA]; norm_num,
    ⟨⟨Submodule.Quotient.mk ⟨α₀, hmem_sat⟩, 0, fun hzero ↦ ?_⟩⟩⟩
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.Quotient.mk_eq_zero (R₂.submoduleOf _)).mp hzero)
  have hval := congrFun (congrArg Subtype.val hk) 0
  change (k • ((2 : ℤ) • (α₀ : Fin 2 → ℚ))) 0 = (α₀ : Fin 2 → ℚ) 0 at hval
  rw [Pi.smul_apply, Pi.smul_apply, coe_typeASimpleRootBasis_apply 2 0,
    typeASimpleRoot_apply] at hval
  simp only [↓reduceIte, zsmul_eq_mul, Int.cast_ofNat, mul_one] at hval
  have h2k : k * 2 = 1 := Int.cast_injective (α := ℚ) (by simpa using hval); omega
end PaperLib.IntegralLattice
