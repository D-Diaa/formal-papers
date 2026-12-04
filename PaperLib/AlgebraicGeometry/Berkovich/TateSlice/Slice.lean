module

public import PaperLib.AlgebraicGeometry.Berkovich.TateSlice.Eval

/-!
# Last-Coordinate Slice Expansions and Canonical Embeddings for Tate Algebras

This module develops last-coordinate slice expansions, the canonical variable-extension embedding,
and the canonical polynomial embedding for unit-polyradius Tate algebras
`MvPowerSeries.TateAlgebra (n + 1) F`:

1. **Last-coordinate slice extraction (`sliceCoeff`, `sliceCoeffLinearMap`)**:
   - `F`-linear last-coordinate slice extraction `sliceCoeff` and `sliceCoeffLinearMap`, slice
     extensionality `ext_sliceCoeff`, shift identities `sliceCoeff_X_last_pow` and
     `sliceCoeff_mul_X_last_pow`, norm identities `norm_sliceCoeff_le`, `continuous_sliceCoeff`,
     `norm_eq_iSup_sliceCoeff`, `exists_norm_sliceCoeff_eq`, and decay
     `tendsto_norm_sliceCoeff_atTop`.
2. **Canonical embeddings, slice series expansion, and evaluation compatibilities**:
   - Canonical isometric variable-extension `F`-algebra embedding `castSuccAlgHom` (preserving and
     reflecting units via `isUnit_castSuccAlgHom_iff`), unconditional slice series expansion
     `hasSum_sliceCoeff` and `tsum_sliceCoeff`, left scalar compatibility
     `sliceCoeff_castSuccAlgHom_mul`, and Cauchy slice products `sliceCoeff_mul` and
     `sliceCoeff_mul_antidiagonal`.
   - Injective polynomial embedding `polyToTate` (`sliceCoeff_polyToTate`, `polyToTate_injective`)
     and closed unit-polydisc evaluation compatibilities `eval_castSuccAlgHom`,
     `eval_castSuccAlgHom_snoc`, `eval_polyToTate_snoc`, and `eval_polyToTate_snoc_eq_sum`.

## Main declarations

- `MvPowerSeries.TateAlgebra.sliceCoeff`, `MvPowerSeries.TateAlgebra.sliceCoeffLinearMap`:
  last-coordinate slice extraction `TateAlgebra (n + 1) F →ₗ[F] TateAlgebra n F`.
- `MvPowerSeries.TateAlgebra.castSuccAlgHom`, `MvPowerSeries.TateAlgebra.hasSum_sliceCoeff`,
  `MvPowerSeries.TateAlgebra.sliceCoeff_mul`, `MvPowerSeries.TateAlgebra.polyToTate`: isometric
  variable-extension embedding, slice series expansion, Cauchy slice product, and canonical
  polynomial embedding.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MvPowerSeries

namespace TateAlgebra

/-! ### 1. Slice coefficients and canonical embeddings -/

section SliceAndEmbeddings

variable {n : ℕ} {F : Type*} [NormedCommRing F] [IsUltrametricDist F]

/-- The `s`-th last-coordinate slice series `f_s ∈ TateAlgebra n F` of `f ∈ TateAlgebra (n + 1) F`,
with `J`-th coefficient `coeff (snocFinsupp J s) f`. -/
noncomputable def sliceCoeff (f : TateAlgebra (n + 1) F) (s : ℕ) : TateAlgebra n F :=
  ⟨fun J ↦ coeff (snocFinsupp J s) f, MvPowerSeries.IsRestricted.mem_subring.mpr <| by
    have hinj : Function.Injective fun J : Fin n →₀ ℕ ↦ snocFinsupp J s :=
      fun _ _ h ↦ (snocFinsupp_inj.mp h).1
    change Tendsto (fun t : Fin n →₀ ℕ ↦
      ‖coeff (snocFinsupp t s) f‖ * t.prod ((fun _ : Fin n ↦ (1 : ℝ)) · ^ ·)) cofinite (𝓝 0)
    simpa [Function.comp_def] using (tendsto_norm_coeff_cofinite f).comp hinj.tendsto_cofinite⟩

/-- Explicit formal power series coercion for `TateAlgebra.sliceCoeff`. -/
@[simp, grind =]
theorem coe_sliceCoeff (f : TateAlgebra (n + 1) F) (s : ℕ) :
    ((sliceCoeff f s : TateAlgebra n F) : MvPowerSeries (Fin n) F) =
      fun J ↦ coeff (snocFinsupp J s) f :=
  rfl

/-- The `J`-th coefficient of `sliceCoeff f s` equals the `snocFinsupp J s`-th coefficient of
`f`. -/
@[simp, grind =]
theorem coeff_sliceCoeff (f : TateAlgebra (n + 1) F) (s : ℕ) (J : Fin n →₀ ℕ) :
    coeff J (sliceCoeff f s) = coeff (snocFinsupp J s) f :=
  rfl

/-- The constant coefficient of the `0`-th slice `sliceCoeff f 0` equals `constantCoeff f`. -/
@[simp, grind =]
theorem constantCoeff_sliceCoeff_zero (f : TateAlgebra (n + 1) F) :
    constantCoeff (sliceCoeff f 0) = constantCoeff f := by
  rw [← coeff_zero, coeff_sliceCoeff, snocFinsupp_zero_zero, coeff_zero]

/-- Every slice series `sliceCoeff f s` expands as `∑' J, monomial J (coeff (snocFinsupp J s) f)`,
where the series converges unconditionally by `hasSum_monomial_coeff`. -/
theorem sliceCoeff_def (f : TateAlgebra (n + 1) F) (s : ℕ) :
    sliceCoeff f s = ∑' J : Fin n →₀ ℕ, monomial J (coeff (snocFinsupp J s) f) := by
  simpa using (tsum_monomial_coeff (sliceCoeff f s)).symm

/-- Two series in `TateAlgebra (n + 1) F` are equal if and only if all of their slice coefficients
in `TateAlgebra n F` agree. -/
theorem ext_sliceCoeff {f g : TateAlgebra (n + 1) F} :
    f = g ↔ ∀ s : ℕ, sliceCoeff f s = sliceCoeff g s := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ext fun I ↦ ?_⟩
  rw [← snocFinsupp_initFinsupp_last I, ← coeff_sliceCoeff, ← coeff_sliceCoeff, h]

/-- Every slice coefficient of `0 : TateAlgebra (n + 1) F` is `0`. -/
@[simp, grind =]
theorem sliceCoeff_zero (s : ℕ) : sliceCoeff (0 : TateAlgebra (n + 1) F) s = 0 :=
  ext fun _ ↦ by simp

/-- Extracting the `s`-th slice coefficient is additive. -/
@[simp, grind =]
theorem sliceCoeff_add (f g : TateAlgebra (n + 1) F) (s : ℕ) :
    sliceCoeff (f + g) s = sliceCoeff f s + sliceCoeff g s :=
  ext fun _ ↦ by simp

/-- Extracting the `s`-th slice coefficient commutes with negation. -/
@[simp, grind =]
theorem sliceCoeff_neg (f : TateAlgebra (n + 1) F) (s : ℕ) :
    sliceCoeff (-f) s = -sliceCoeff f s :=
  ext fun _ ↦ by simp

/-- Extracting the `s`-th slice coefficient commutes with subtraction. -/
@[simp, grind =]
theorem sliceCoeff_sub (f g : TateAlgebra (n + 1) F) (s : ℕ) :
    sliceCoeff (f - g) s = sliceCoeff f s - sliceCoeff g s :=
  ext fun _ ↦ by simp

/-- Extracting the `s`-th slice coefficient commutes with scalar multiplication by `F`. -/
@[simp, grind =]
theorem sliceCoeff_smul (c : F) (f : TateAlgebra (n + 1) F) (s : ℕ) :
    sliceCoeff (c • f) s = c • sliceCoeff f s :=
  ext fun _ ↦ by simp

/-- The `s`-th slice extraction bundled as an `F`-linear map
`TateAlgebra (n + 1) F →ₗ[F] TateAlgebra n F`. -/
noncomputable def sliceCoeffLinearMap (s : ℕ) :
    TateAlgebra (n + 1) F →ₗ[F] TateAlgebra n F where
  toFun f := sliceCoeff f s
  map_add' f g := sliceCoeff_add f g s
  map_smul' c f := sliceCoeff_smul c f s

/-- Explicit function formula for `TateAlgebra.sliceCoeffLinearMap`. -/
theorem sliceCoeffLinearMap_def (s : ℕ) :
    ⇑(sliceCoeffLinearMap s : TateAlgebra (n + 1) F →ₗ[F] TateAlgebra n F) =
      fun f ↦ sliceCoeff f s :=
  rfl

/-- Applying `sliceCoeffLinearMap s` to `f` returns `sliceCoeff f s`. -/
@[simp, grind =]
theorem sliceCoeffLinearMap_apply (s : ℕ) (f : TateAlgebra (n + 1) F) :
    sliceCoeffLinearMap s f = sliceCoeff f s :=
  rfl

/-- Extracting the `s`-th slice coefficient distributes over finite sums. -/
@[simp, grind =]
theorem sliceCoeff_sum {ι : Type*} (S : Finset ι) (f : ι → TateAlgebra (n + 1) F) (s : ℕ) :
    sliceCoeff (∑ i ∈ S, f i) s = ∑ i ∈ S, sliceCoeff (f i) s :=
  map_sum (sliceCoeffLinearMap s) f S

/-- The `s`-th slice coefficient of `monomial (snocFinsupp J s₀) a` is `monomial J a` when
`s = s₀` and `0` otherwise. -/
@[simp, grind =]
theorem sliceCoeff_monomial_snoc (J : Fin n →₀ ℕ) (s₀ s : ℕ) (a : F) :
    sliceCoeff (monomial (snocFinsupp J s₀) a) s = if s = s₀ then monomial J a else 0 := by
  rcases eq_or_ne s s₀ with rfl | hs
  · exact ext fun _ ↦ by simp
  · exact ext fun _ ↦ by simp [hs]

/-- The `s`-th slice coefficient of `X (Fin.last n) ^ s₀` is `1` at `s = s₀` and `0` otherwise. -/
@[simp, grind =]
theorem sliceCoeff_X_last_pow (s₀ s : ℕ) :
    sliceCoeff ((X (Fin.last n) : TateAlgebra (n + 1) F) ^ s₀) s = if s = s₀ then 1 else 0 := by
  have hX : (X (Fin.last n) : TateAlgebra (n + 1) F) ^ s₀ =
      monomial (snocFinsupp (0 : Fin n →₀ ℕ) s₀) 1 := by
    rw [snocFinsupp_zero_eq_single, X_pow_eq_monomial]
  rw [hX, sliceCoeff_monomial_snoc, monomial_zero_eq_C, map_one]

/-- The `s`-th slice coefficient of `1 ∈ TateAlgebra (n + 1) F` is `1` at `s = 0` and `0`
otherwise. -/
@[simp, grind =]
theorem sliceCoeff_one (s : ℕ) :
    sliceCoeff (1 : TateAlgebra (n + 1) F) s = if s = 0 then 1 else 0 := by
  simpa using sliceCoeff_X_last_pow (F := F) 0 s

/-- The `s`-th slice coefficient of `X (Fin.last n)` is `1` at `s = 1` and `0` otherwise. -/
@[simp, grind =]
theorem sliceCoeff_X_last (s : ℕ) :
    sliceCoeff (X (Fin.last n) : TateAlgebra (n + 1) F) s = if s = 1 then 1 else 0 := by
  simpa using sliceCoeff_X_last_pow (F := F) 1 s

/-- Multiplying `f` by `X (Fin.last n) ^ s₀` shifts slice coefficients upward by `s₀`. -/
@[simp, grind =]
theorem sliceCoeff_mul_X_last_pow (f : TateAlgebra (n + 1) F) (s₀ s : ℕ) :
    sliceCoeff (f * X (Fin.last n) ^ s₀) s = if s₀ ≤ s then sliceCoeff f (s - s₀) else 0 := by
  refine ext fun J ↦ ?_
  rw [X_pow_eq_monomial, coeff_sliceCoeff, coeff_apply]
  have hmul : ((f * monomial (Finsupp.single (Fin.last n) s₀) 1 : TateAlgebra (n + 1) F) :
      MvPowerSeries (Fin (n + 1)) F) =
      (f : MvPowerSeries (Fin (n + 1)) F) *
        MvPowerSeries.monomial (Finsupp.single (Fin.last n) s₀) 1 := rfl
  rw [hmul, MvPowerSeries.coeff_mul_monomial]
  split_ifs with h₁ h₂ h₂
  · rw [snocFinsupp_sub_single_last, mul_one, coeff_sliceCoeff, coeff_apply]
  · exact False.elim (h₂ ((single_last_le_snocFinsupp_iff J s₀ s).mp h₁))
  · exact False.elim (h₁ ((single_last_le_snocFinsupp_iff J s₀ s).mpr h₂))
  · simp

/-- Left-multiplying `f` by `X (Fin.last n) ^ s₀` shifts slice coefficients upward by `s₀`. -/
@[simp, grind =]
theorem sliceCoeff_X_last_pow_mul (s₀ : ℕ) (f : TateAlgebra (n + 1) F) (s : ℕ) :
    sliceCoeff (X (Fin.last n) ^ s₀ * f) s = if s₀ ≤ s then sliceCoeff f (s - s₀) else 0 := by
  rw [mul_comm, sliceCoeff_mul_X_last_pow]

/-- Every slice coefficient of `f` has Gauss norm bounded above by `‖f‖`. -/
theorem norm_sliceCoeff_le (f : TateAlgebra (n + 1) F) (s : ℕ) :
    ‖sliceCoeff f s‖ ≤ ‖f‖ :=
  (norm_le_iff (norm_nonneg f)).mpr fun J ↦ by
    rw [coeff_sliceCoeff]
    exact norm_coeff_le_norm f (snocFinsupp J s)

/-- Extracting the `s`-th slice coefficient is `1`-Lipschitz and hence continuous. -/
@[continuity, fun_prop]
theorem continuous_sliceCoeff (s : ℕ) :
    Continuous (fun f : TateAlgebra (n + 1) F ↦ sliceCoeff f s) :=
  AddMonoidHomClass.continuous_of_bound (sliceCoeffLinearMap s) 1 fun f ↦ by
    simpa using norm_sliceCoeff_le f s

/-- The Gauss norm of `f ∈ TateAlgebra (n + 1) F` is the supremum of the Gauss norms of its slice
coefficients. -/
theorem norm_eq_iSup_sliceCoeff (f : TateAlgebra (n + 1) F) :
    ‖f‖ = ⨆ s : ℕ, ‖sliceCoeff f s‖ := by
  have hbdd : BddAbove (range fun s : ℕ ↦ ‖sliceCoeff f s‖) :=
    ⟨‖f‖, by rintro _ ⟨s, rfl⟩; exact norm_sliceCoeff_le f s⟩
  refine le_antisymm ?_ (ciSup_le (norm_sliceCoeff_le f))
  refine (norm_le_iff (Real.iSup_nonneg fun s ↦ norm_nonneg (sliceCoeff f s))).mpr fun I ↦ ?_
  have hI : ‖coeff I f‖ = ‖coeff (initFinsupp I) (sliceCoeff f (I (Fin.last n)))‖ := by
    rw [coeff_sliceCoeff, snocFinsupp_initFinsupp_last]
  rw [hI]
  exact (norm_coeff_le_norm (sliceCoeff f (I (Fin.last n))) (initFinsupp I)).trans
    (le_ciSup hbdd (I (Fin.last n)))

/-- Every `f ∈ TateAlgebra (n + 1) F` attains its Gauss norm at some slice index `s : ℕ`. -/
theorem exists_norm_sliceCoeff_eq (f : TateAlgebra (n + 1) F) :
    ∃ s : ℕ, ‖sliceCoeff f s‖ = ‖f‖ := by
  obtain ⟨I, hI⟩ := exists_norm_coeff_eq_norm f
  refine ⟨I (Fin.last n), le_antisymm (norm_sliceCoeff_le f _) ?_⟩
  have hcoeff : coeff (initFinsupp I) (sliceCoeff f (I (Fin.last n))) = coeff I f := by
    rw [coeff_sliceCoeff, snocFinsupp_initFinsupp_last]
  rw [← hI, ← hcoeff]
  exact norm_coeff_le_norm (sliceCoeff f (I (Fin.last n))) (initFinsupp I)

/-- As `s → ∞`, the Gauss norms `‖sliceCoeff f s‖` tend to `0`. -/
theorem tendsto_norm_sliceCoeff_atTop (f : TateAlgebra (n + 1) F) :
    Tendsto (fun s : ℕ ↦ ‖sliceCoeff f s‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin := finite_le_norm_coeff f hε
  let S : Finset ℕ := hfin.toFinset.image fun I ↦ I (Fin.last n)
  refine ⟨S.sup id + 1, fun s hs ↦ ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
  obtain ⟨J, hJ⟩ := exists_norm_coeff_eq_norm (sliceCoeff f s)
  rw [← hJ, coeff_sliceCoeff]
  by_contra! hle
  have hmem : snocFinsupp J s ∈ hfin.toFinset := hfin.mem_toFinset.mpr hle
  have hs_mem : s ∈ S := Finset.mem_image.mpr ⟨snocFinsupp J s, hmem, snocFinsupp_last J s⟩
  have hs_le : s ≤ S.sup id := Finset.le_sup (f := id) hs_mem
  omega

/-- Canonical variable-extension `F`-algebra embedding `TateAlgebra n F →ₐ[F] TateAlgebra (n + 1) F`
sending `X i` to `X i.castSucc` via `MvPowerSeries.rename Fin.castSuccEmb`. -/
noncomputable def castSuccAlgHom : TateAlgebra n F →ₐ[F] TateAlgebra (n + 1) F where
  toFun g := ⟨MvPowerSeries.rename Fin.castSuccEmb (g : MvPowerSeries (Fin n) F),
    MvPowerSeries.IsRestricted.rename_of_injective Fin.castSuccEmb g.2⟩
  map_one' := Subtype.ext (map_one (MvPowerSeries.rename Fin.castSuccEmb))
  map_mul' f g := Subtype.ext
    (map_mul (MvPowerSeries.rename Fin.castSuccEmb) (f : MvPowerSeries (Fin n) F) g)
  map_zero' := Subtype.ext (map_zero (MvPowerSeries.rename Fin.castSuccEmb))
  map_add' f g := Subtype.ext
    (map_add (MvPowerSeries.rename Fin.castSuccEmb) (f : MvPowerSeries (Fin n) F) g)
  commutes' c := Subtype.ext (MvPowerSeries.rename_C Fin.castSuccEmb c)

/-- Explicit subtype formula for `TateAlgebra.castSuccAlgHom`. -/
theorem castSuccAlgHom_def (g : TateAlgebra n F) :
    castSuccAlgHom g = ⟨MvPowerSeries.rename Fin.castSuccEmb (g : MvPowerSeries (Fin n) F),
      MvPowerSeries.IsRestricted.rename_of_injective Fin.castSuccEmb g.2⟩ :=
  rfl

/-- Explicit coercion formula for `TateAlgebra.castSuccAlgHom`. -/
@[simp, grind =]
theorem coe_castSuccAlgHom (g : TateAlgebra n F) :
    ((castSuccAlgHom g : TateAlgebra (n + 1) F) : MvPowerSeries (Fin (n + 1)) F) =
      MvPowerSeries.rename Fin.castSuccEmb (g : MvPowerSeries (Fin n) F) :=
  rfl

/-- The `I`-th coefficient of `castSuccAlgHom g` is `coeff (initFinsupp I) g` when the last
exponent `I (Fin.last n)` vanishes, and `0` otherwise. -/
@[simp, grind =]
theorem coeff_castSuccAlgHom (g : TateAlgebra n F) (I : Fin (n + 1) →₀ ℕ) :
    coeff I (castSuccAlgHom g) = if I (Fin.last n) = 0 then coeff (initFinsupp I) g else 0 := by
  rw [coeff_apply, coe_castSuccAlgHom]
  split_ifs with hlast
  · have hI : I = Finsupp.embDomain Fin.castSuccEmb (initFinsupp I) := by
      rw [← snocFinsupp_zero_eq_embDomain, ← hlast, snocFinsupp_initFinsupp_last]
    conv_lhs => rw [hI]
    rw [MvPowerSeries.coeff_embDomain_rename]
    rfl
  · refine MvPowerSeries.coeff_rename_eq_zero Fin.castSuccEmb
      (g : MvPowerSeries (Fin n) F) ?_
    rintro ⟨J, rfl⟩
    apply hlast
    rw [← Finsupp.embDomain_eq_mapDomain Fin.castSuccEmb, ← snocFinsupp_zero_eq_embDomain,
      snocFinsupp_last]

/-- The variable-extension embedding `castSuccAlgHom` preserves constant coefficients. -/
@[simp, grind =]
theorem constantCoeff_castSuccAlgHom (g : TateAlgebra n F) :
    constantCoeff (castSuccAlgHom g) = constantCoeff g := by
  rw [← coeff_zero, coeff_castSuccAlgHom]
  simp

/-- `castSuccAlgHom` sends constant series `C c` to `C c`. -/
@[simp, grind =]
theorem castSuccAlgHom_C (c : F) : castSuccAlgHom (C c : TateAlgebra n F) = C c :=
  castSuccAlgHom.commutes c

/-- `castSuccAlgHom` sends each coordinate variable `X i` to `X i.castSucc`. -/
@[simp, grind =]
theorem castSuccAlgHom_X (i : Fin n) : castSuccAlgHom (X i : TateAlgebra n F) = X i.castSucc :=
  Subtype.ext (MvPowerSeries.rename_X Fin.castSuccEmb i)

/-- `castSuccAlgHom` sends `monomial J a` to `monomial (snocFinsupp J 0) a`. -/
@[simp, grind =]
theorem castSuccAlgHom_monomial (J : Fin n →₀ ℕ) (a : F) :
    castSuccAlgHom (monomial J a) = monomial (snocFinsupp J 0) a := by
  refine ext fun I ↦ ?_
  rw [coeff_castSuccAlgHom, coeff_monomial, coeff_monomial]
  have heq : (I = snocFinsupp J 0) ↔ (I (Fin.last n) = 0 ∧ initFinsupp I = J) := by
    conv_lhs => rw [← snocFinsupp_initFinsupp_last I]
    rw [snocFinsupp_inj, and_comm]
  by_cases hlast : I (Fin.last n) = 0 <;> simp [heq, hlast]

/-- The `s`-th slice coefficient of `castSuccAlgHom g` is `g` when `s = 0` and `0` otherwise. -/
@[simp, grind =]
theorem sliceCoeff_castSuccAlgHom (g : TateAlgebra n F) (s : ℕ) :
    sliceCoeff (castSuccAlgHom g) s = if s = 0 then g else 0 := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact ext fun _ ↦ by simp
  · exact ext fun _ ↦ by simp [hs]

/-- The `s`-th slice coefficient of a constant series `C c ∈ TateAlgebra (n + 1) F` is `C c` at
`s = 0` and `0` otherwise. -/
@[simp, grind =]
theorem sliceCoeff_C (c : F) (s : ℕ) :
    sliceCoeff (C c : TateAlgebra (n + 1) F) s = if s = 0 then C c else 0 := by
  rw [← castSuccAlgHom_C, sliceCoeff_castSuccAlgHom]

/-- The `s`-th slice coefficient of an initial coordinate variable
`X i.castSucc ∈ TateAlgebra (n + 1) F` is `X i` at `s = 0` and `0` otherwise. -/
@[simp, grind =]
theorem sliceCoeff_X_castSucc (i : Fin n) (s : ℕ) :
    sliceCoeff (X i.castSucc : TateAlgebra (n + 1) F) s = if s = 0 then X i else 0 := by
  rw [← castSuccAlgHom_X, sliceCoeff_castSuccAlgHom]

/-- The `s`-th slice coefficient of `castSuccAlgHom g * X (Fin.last n) ^ s₀` equals `g` at `s = s₀`
and `0` otherwise. -/
theorem sliceCoeff_castSuccAlgHom_mul_X_last_pow (g : TateAlgebra n F) (s₀ s : ℕ) :
    sliceCoeff (castSuccAlgHom g * X (Fin.last n) ^ s₀) s = if s = s₀ then g else 0 := by
  rw [sliceCoeff_mul_X_last_pow, sliceCoeff_castSuccAlgHom]
  split_ifs <;> first | rfl | omega

/-- The canonical variable-extension embedding `castSuccAlgHom` preserves the Gauss norm. -/
@[simp, grind =]
theorem norm_castSuccAlgHom (g : TateAlgebra n F) : ‖castSuccAlgHom g‖ = ‖g‖ := by
  refine le_antisymm ((norm_le_iff (norm_nonneg g)).mpr fun I ↦ ?_)
    ((norm_le_iff (norm_nonneg (castSuccAlgHom g))).mpr fun J ↦ ?_)
  · rw [coeff_castSuccAlgHom]
    split_ifs
    · exact norm_coeff_le_norm g (initFinsupp I)
    · simp [norm_nonneg]
  · have hJ : coeff J g = coeff (snocFinsupp J 0) (castSuccAlgHom g) := by simp
    rw [hJ]
    exact norm_coeff_le_norm (castSuccAlgHom g) (snocFinsupp J 0)

/-- `castSuccAlgHom` is an isometry for the Gauss norm. -/
theorem isometry_castSuccAlgHom : Isometry (castSuccAlgHom (n := n) (F := F)) :=
  AddMonoidHomClass.isometry_of_norm castSuccAlgHom norm_castSuccAlgHom

/-- `castSuccAlgHom` is injective. -/
theorem castSuccAlgHom_injective : Function.Injective (castSuccAlgHom (n := n) (F := F)) :=
  isometry_castSuccAlgHom.injective

/-- `castSuccAlgHom` is continuous for the Gauss norm. -/
@[continuity, fun_prop]
theorem continuous_castSuccAlgHom : Continuous (castSuccAlgHom (n := n) (F := F)) :=
  isometry_castSuccAlgHom.continuous

/-- Every `f ∈ TateAlgebra (n + 1) F` expands unconditionally in the Gauss norm topology as
`∑_{s ≥ 0} castSuccAlgHom (sliceCoeff f s) * X (Fin.last n) ^ s`. -/
theorem hasSum_sliceCoeff (f : TateAlgebra (n + 1) F) :
    HasSum (fun s : ℕ ↦ castSuccAlgHom (sliceCoeff f s) * X (Fin.last n) ^ s) f := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_norm_sliceCoeff_atTop f)) (ε / 2) (half_pos hε)
  refine ⟨Finset.range N, fun S hS ↦ ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [norm_eq_iSup_sliceCoeff]
  refine Real.iSup_le (fun s ↦ ?_) (half_pos hε).le
  rw [sliceCoeff_sub, sliceCoeff_sum]
  simp only [sliceCoeff_castSuccAlgHom_mul_X_last_pow, Finset.sum_ite_eq]
  split_ifs with hs
  · simp [(half_pos hε).le]
  · rw [zero_sub, norm_neg]
    have hsN : N ≤ s := by
      by_contra! hlt
      exact hs (hS (Finset.mem_range.mpr hlt))
    have hNs := hN s hsN
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hNs
    exact hNs.le

/-- `tsum` slice expansion of `f ∈ TateAlgebra (n + 1) F` in powers of `X (Fin.last n)`. -/
theorem tsum_sliceCoeff (f : TateAlgebra (n + 1) F) :
    (∑' s : ℕ, castSuccAlgHom (sliceCoeff f s) * X (Fin.last n) ^ s) = f :=
  (hasSum_sliceCoeff f).tsum_eq

/-- Left multiplication by `castSuccAlgHom g` acts slice-by-slice as left multiplication by `g`. -/
@[simp, grind =]
theorem sliceCoeff_castSuccAlgHom_mul (g : TateAlgebra n F) (f : TateAlgebra (n + 1) F) (s : ℕ) :
    sliceCoeff (castSuccAlgHom g * f) s = g * sliceCoeff f s := by
  let L : TateAlgebra (n + 1) F →+ TateAlgebra n F :=
    (sliceCoeffLinearMap s).toAddMonoidHom.comp (AddMonoidHom.mulLeft (castSuccAlgHom g))
  have hL : Continuous L := (continuous_sliceCoeff s).comp (continuous_const_mul _)
  have hs := (hasSum_sliceCoeff f).map L hL
  have hfun : (L ∘ fun k : ℕ ↦ castSuccAlgHom (sliceCoeff f k) * X (Fin.last n) ^ k) =
      fun k : ℕ ↦ if k = s then g * sliceCoeff f s else 0 := by
    funext k
    change sliceCoeff (castSuccAlgHom g * (castSuccAlgHom (sliceCoeff f k) * X (Fin.last n) ^ k)) s
      = if k = s then g * sliceCoeff f s else 0
    rw [← mul_assoc, ← map_mul, sliceCoeff_castSuccAlgHom_mul_X_last_pow]
    split_ifs with h₁ h₂ <;> subst_vars <;> tauto
  rw [hfun] at hs
  exact hs.unique (hasSum_ite_eq s (g * sliceCoeff f s))

/-- An element `g ∈ TateAlgebra n F` maps to a unit under `castSuccAlgHom` if and only if `g` is a
unit in `TateAlgebra n F`. -/
@[simp, grind =]
theorem isUnit_castSuccAlgHom_iff {g : TateAlgebra n F} :
    IsUnit (castSuccAlgHom g) ↔ IsUnit g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map castSuccAlgHom⟩
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp h
  exact isUnit_iff_exists_inv.mpr
    ⟨sliceCoeff u 0, by simpa using congrArg (fun f ↦ sliceCoeff f 0) hu⟩

/-- Cauchy product formula for slice coefficients: the `s`-th slice coefficient of `f₁ * f₂` is
`∑ k ∈ Finset.range (s + 1), sliceCoeff f₁ k * sliceCoeff f₂ (s - k)`. -/
theorem sliceCoeff_mul (f₁ f₂ : TateAlgebra (n + 1) F) (s : ℕ) :
    sliceCoeff (f₁ * f₂) s =
      ∑ k ∈ Finset.range (s + 1), sliceCoeff f₁ k * sliceCoeff f₂ (s - k) := by
  let L : TateAlgebra (n + 1) F →+ TateAlgebra n F :=
    (sliceCoeffLinearMap s).toAddMonoidHom.comp (AddMonoidHom.mulRight f₂)
  have hs := (hasSum_sliceCoeff f₁).map L ((continuous_sliceCoeff s).comp (continuous_mul_const _))
  have hfun : (L ∘ fun k : ℕ ↦ castSuccAlgHom (sliceCoeff f₁ k) * X (Fin.last n) ^ k) =
      fun k : ℕ ↦ if k ≤ s then sliceCoeff f₁ k * sliceCoeff f₂ (s - k) else 0 := by
    funext k
    change sliceCoeff (castSuccAlgHom (sliceCoeff f₁ k) * X (Fin.last n) ^ k * f₂) s =
      if k ≤ s then sliceCoeff f₁ k * sliceCoeff f₂ (s - k) else 0
    rw [mul_assoc, mul_comm (X (Fin.last n) ^ k) f₂, sliceCoeff_castSuccAlgHom_mul,
      sliceCoeff_mul_X_last_pow, mul_ite, mul_zero]
  rw [hfun] at hs
  refine (hs.unique (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_)).trans
    (Finset.sum_congr rfl fun k hk ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)])
  rw [Finset.mem_range, not_lt] at hk
  simp [show ¬ k ≤ s by omega]

/-- Antidiagonal Cauchy product formula for slice coefficients. -/
theorem sliceCoeff_mul_antidiagonal (f₁ f₂ : TateAlgebra (n + 1) F) (s : ℕ) :
    sliceCoeff (f₁ * f₂) s =
      ∑ p ∈ Finset.antidiagonal s, sliceCoeff f₁ p.1 * sliceCoeff f₂ p.2 := by
  rw [sliceCoeff_mul, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ sliceCoeff f₁ i * sliceCoeff f₂ j) s]

/-- Canonical ring homomorphism `Polynomial (TateAlgebra n F) →+* TateAlgebra (n + 1) F` sending
coefficients `g ∈ TateAlgebra n F` to `castSuccAlgHom g` and `Polynomial.X` to `X (Fin.last n)`. -/
noncomputable def polyToTate : Polynomial (TateAlgebra n F) →+* TateAlgebra (n + 1) F :=
  Polynomial.eval₂RingHom castSuccAlgHom.toRingHom (X (Fin.last n))

/-- Explicit `Polynomial.eval₂` formula for `TateAlgebra.polyToTate`. -/
theorem polyToTate_def (P : Polynomial (TateAlgebra n F)) :
    polyToTate P = Polynomial.eval₂ castSuccAlgHom.toRingHom (X (Fin.last n)) P :=
  rfl

/-- `polyToTate` sends the polynomial monomial `Polynomial.monomial s g` to
`castSuccAlgHom g * X (Fin.last n) ^ s`. -/
@[simp, grind =]
theorem polyToTate_monomial (s : ℕ) (g : TateAlgebra n F) :
    polyToTate (Polynomial.monomial s g) = castSuccAlgHom g * X (Fin.last n) ^ s := by
  simp [polyToTate_def]

/-- `polyToTate` sends the constant polynomial `Polynomial.C g` to `castSuccAlgHom g`. -/
@[simp, grind =]
theorem polyToTate_C (g : TateAlgebra n F) :
    polyToTate (Polynomial.C g) = castSuccAlgHom g := by
  simp [polyToTate_def]

/-- `polyToTate` sends the polynomial indeterminate `Polynomial.X` to `X (Fin.last n)`. -/
@[simp, grind =]
theorem polyToTate_X :
    polyToTate (Polynomial.X : Polynomial (TateAlgebra n F)) = X (Fin.last n) := by
  simp [polyToTate_def]

/-- The `s`-th slice coefficient of `polyToTate P` recovers the `s`-th polynomial coefficient
`P.coeff s`. -/
@[simp, grind =]
theorem sliceCoeff_polyToTate (P : Polynomial (TateAlgebra n F)) (s : ℕ) :
    sliceCoeff (polyToTate P) s = P.coeff s := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, sliceCoeff_add, hP, hQ, Polynomial.coeff_add]
  | monomial k g =>
    rw [polyToTate_monomial, sliceCoeff_castSuccAlgHom_mul_X_last_pow,
      Polynomial.coeff_monomial_apply]
    split_ifs with h₁ h₂ <;> subst_vars <;> tauto

/-- The canonical polynomial embedding `polyToTate` is injective. -/
theorem polyToTate_injective :
    Function.Injective (polyToTate (n := n) (F := F)) := by
  intro P Q hPQ
  ext s
  rw [← sliceCoeff_polyToTate P s, ← sliceCoeff_polyToTate Q s, hPQ]

/-- Evaluating `castSuccAlgHom g` at `x : Fin (n + 1) → F` in the closed unit polydisc agrees with
evaluating `g` at `Fin.init x`. -/
@[simp, grind =]
theorem eval_castSuccAlgHom [CompleteSpace F] (g : TateAlgebra n F)
    {x : Fin (n + 1) → F} (hx : ∀ i, ‖x i‖ ≤ 1) :
    eval (castSuccAlgHom g) x = eval g (Fin.init x) := by
  have hx' : ∀ i : Fin n, ‖Fin.init x i‖ ≤ 1 := fun i ↦ hx i.castSucc
  have halg : (evalAlgHom x hx).comp castSuccAlgHom = evalAlgHom (Fin.init x) hx' :=
    algHom_ext_of_continuous
      ((continuous_aeval x (fun _ ↦ le_rfl) hx).comp continuous_castSuccAlgHom)
      (continuous_aeval (Fin.init x) (fun _ ↦ le_rfl) hx')
      fun i ↦ by simp [Fin.init]
  simpa using AlgHom.congr_fun halg g

/-- Evaluating `castSuccAlgHom g` at `Fin.snoc x' xₙ` in the closed unit polydisc agrees with
evaluating `g` at `x'`. -/
theorem eval_castSuccAlgHom_snoc [CompleteSpace F] (g : TateAlgebra n F)
    {x' : Fin n → F} (hx' : ∀ i, ‖x' i‖ ≤ 1) {xₙ : F} (hxₙ : ‖xₙ‖ ≤ 1) :
    eval (castSuccAlgHom g) (Fin.snoc (α := fun _ ↦ F) x' xₙ) = eval g x' := by
  have hx : ∀ i : Fin (n + 1), ‖Fin.snoc (α := fun _ ↦ F) x' xₙ i‖ ≤ 1 :=
    Fin.lastCases (by simpa using hxₙ) (fun j ↦ by simpa using hx' j)
  rw [eval_castSuccAlgHom g hx, Fin.init_snoc]

/-- Evaluating `polyToTate P` at `Fin.snoc x' xₙ` in the closed unit polydisc agrees with
evaluating `P.map (evalAlgHom x' hx').toRingHom` at `xₙ`. -/
theorem eval_polyToTate_snoc [CompleteSpace F] (P : Polynomial (TateAlgebra n F))
    {x' : Fin n → F} (hx' : ∀ i, ‖x' i‖ ≤ 1) {xₙ : F} (hxₙ : ‖xₙ‖ ≤ 1) :
    eval (polyToTate P) (Fin.snoc (α := fun _ ↦ F) x' xₙ) =
      (P.map (evalAlgHom x' hx').toRingHom).eval xₙ := by
  have hx : ∀ i : Fin (n + 1), ‖Fin.snoc (α := fun _ ↦ F) x' xₙ i‖ ≤ 1 :=
    Fin.lastCases (by simpa using hxₙ) (fun j ↦ by simpa using hx' j)
  rw [← evalAlgHom_apply (Fin.snoc (α := fun _ ↦ F) x' xₙ) hx (polyToTate P)]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, Polynomial.map_add, Polynomial.eval_add, hP, hQ]
  | monomial s g =>
    rw [polyToTate_monomial, map_mul, map_pow, evalAlgHom_apply, eval_castSuccAlgHom g hx,
      Fin.init_snoc, evalAlgHom_apply, eval_X, Fin.snoc_last, Polynomial.map_monomial,
      Polynomial.eval_monomial]
    exact congrArg (· * xₙ ^ s) (evalAlgHom_apply x' hx' g).symm

/-- Evaluating `polyToTate P` at `Fin.snoc x' xₙ` in the closed unit polydisc equals the finite sum
`∑ s ∈ Finset.range (P.natDegree + 1), eval (P.coeff s) x' * xₙ ^ s`. -/
theorem eval_polyToTate_snoc_eq_sum [CompleteSpace F] (P : Polynomial (TateAlgebra n F))
    {x' : Fin n → F} (hx' : ∀ i, ‖x' i‖ ≤ 1) {xₙ : F} (hxₙ : ‖xₙ‖ ≤ 1) :
    eval (polyToTate P) (Fin.snoc (α := fun _ ↦ F) x' xₙ) =
      ∑ s ∈ Finset.range (P.natDegree + 1), eval (P.coeff s) x' * xₙ ^ s := by
  rw [eval_polyToTate_snoc P hx' hxₙ, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_congr rfl fun s _ ↦ congrArg (· * xₙ ^ s) (evalAlgHom_apply x' hx' (P.coeff s))

end SliceAndEmbeddings

end TateAlgebra

end MvPowerSeries
