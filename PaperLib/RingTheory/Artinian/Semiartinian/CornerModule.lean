module

public import PaperLib.RingTheory.Artinian.Semiartinian.DicksonTorsion
public import TauCeti.RingTheory.Morita.Corner

/-!
# Idempotent Corner Modules, Coinduction, and Semiartinian Descent

Let `A` be a ring and `e : A` be an idempotent (`he : IsIdempotentElem e`). Building directly on
`TauCeti.RingTheory.Idempotents.Module` and `TauCeti.RingTheory.Morita.Corner` — which supply
the corner functor `T_e(M) = ↥(e • (⊤ : Submodule ℤ M))`, the left `A`-module structure
`IsIdempotentElem.instModuleSmulTopLinearMap` on `↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N`,
the unit `IsIdempotentElem.smulTopActionHom`, and the counit equivalence
`IsIdempotentElem.smulTopCoindEquiv` — this module develops exactness, submodule correspondence,
coinduction adjunction, essential socle preservation, and corner ascent/descent for semiartinianity
and left Dickson splitting.

## Main definitions

- `PaperLib.IsIdempotentElem.cornerToSmulTop`: canonical `he.Corner`-linear embedding
  `he.Corner →ₗ[he.Corner] ↥(e • (⊤ : Submodule ℤ A))`.
- `PaperLib.IsIdempotentElem.smulTopLinearMap`, `PaperLib.IsIdempotentElem.smulTopLinearEquiv`:
  functoriality of the corner functor `T_e(M) = ↥(e • (⊤ : Submodule ℤ M))` on `A`-linear maps and
  equivalences.
- `PaperLib.IsIdempotentElem.smulSubmodule`, `PaperLib.IsIdempotentElem.smulQuotientLinearEquiv`,
  `PaperLib.IsIdempotentElem.liftSmulSubmodule`: submodule restriction `Q ↦ e • Q`, quotient
  commutation `e • (M ⧸ Q) ≃ₗ[he.Corner] (e • M) ⧸ (e • Q)`, and maximal submodule lift.
- `PaperLib.IsIdempotentElem.smulTopCoindMap`, `PaperLib.IsIdempotentElem.smulTopAdjEquiv`:
  functoriality and adjunction equivalence for coinduction `N ↦ (eA →ₗ[he.Corner] N)`.
- `PaperLib.IsIdempotentElem.evalSubmodule`: evaluation submodule `{f he.smulTopGen | f ∈ X}` of
  `N` for an `A`-submodule `X` of `eA →ₗ[he.Corner] N`.

## Main results

- `PaperLib.IsIdempotentElem.range_smulTopLinearMap_eq_ker`,
  `PaperLib.IsIdempotentElem.isCompl_smulSubmodule`,
  `PaperLib.IsIdempotentElem.smulSubmodule_liftSmulSubmodule`,
  `PaperLib.IsIdempotentElem.smulSubmodule_span_coe`: exactness and submodule correspondence of
  `T_e`.
- `PaperLib.IsIdempotentElem.smul_eq_smulTopCoindEquiv_symm`,
  `PaperLib.IsIdempotentElem.evalSubmodule_ne_bot`,
  `PaperLib.IsIdempotentElem.smulSubmodule_ne_bot_of_ne_bot`,
  `PaperLib.IsIdempotentElem.smul_submodule_ne_bot`: counit action formula and non-vanishing of
  evaluation and corner submodules.
- `PaperLib.IsIdempotentElem.exists_isSimpleModule_le_of_isSimpleModule_le_evalSubmodule`,
  `PaperLib.IsIdempotentElem.isEssential_socle_smulTopLinearMap`: simple-submodule lifting and
  essential socle preservation under coinduction.
- `PaperLib.Module.isEssential_socle_prod`, `PaperLib.Module.isEssential_socle_pi_of_finite`,
  `PaperLib.Module.isSemiartinian_of_sum_eq_one`,
  `PaperLib.IsIdempotentElem.isSemiartinian_smul_top`,
  `PaperLib.IsIdempotentElem.isSemiartinian_corner`,
  `PaperLib.CompleteOrthogonalIdempotents.isSemiartinian`,
  `PaperLib.CompleteOrthogonalIdempotents.isSemiartinian_iff`,
  `PaperLib.CompleteOrthogonalIdempotents.isSemiartinian_ring`,
  `PaperLib.CompleteOrthogonalIdempotents.isSemiartinian_ring_iff`: semiartinian ascent and descent
  for idempotent corners and complete orthogonal idempotent decompositions.
- `PaperLib.Ring.HasLeftDicksonSplitting.corner`: Năstăsescu–Torrecillas descent of left Dickson
  splitting to corner rings.
- Concrete examples and counterexamples on `ℚ × ℚ` and `ℤ × ℤ` at `(1, 0)`:
  `PaperLib.IsIdempotentElem.isEssential_socle_smulTopLinearMap_ratProd`,
  `PaperLib.IsIdempotentElem.isSemiartinian_ratProd`,
  `PaperLib.IsIdempotentElem.not_isSemiartinian_corner_fst_intProd`,
  `PaperLib.IsIdempotentElem.not_isSemiartinian_intProd`,
  `PaperLib.Ring.hasLeftDicksonSplitting_corner_fst_ratProd`,
  `PaperLib.Ring.not_hasLeftDicksonSplitting_corner_fst_intProd`.

## References

- F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., Graduate Texts in
  Mathematics 13, Springer, 1992, DOI `10.1007/978-1-4612-4418-9`.
- B. Stenström, *Rings of Quotients*, Grundlehren der mathematischen Wissenschaften 217,
  Springer, 1975, DOI `10.1007/978-3-642-66066-5`.
- C. Năstăsescu and N. Popescu, *Anneaux semi-artiniens*, Bull. Soc. Math. France 96 (1968),
  357–368, DOI `10.24033/bsmf.1673`.
- T.-Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  DOI `10.1007/978-1-4612-0525-8`.
-/

public section

open scoped Pointwise

universe u v w

namespace PaperLib

/-! ### Section 1: Corner functor `T_e(M) = e • M`, exactness, and submodules -/

namespace IsIdempotentElem

open _root_.IsIdempotentElem

section CornerRingPiece

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)

/-- Acting on the canonical generator `he.smulTopGen = e` by `b : he.Corner` produces `b.1`. -/
theorem smul_smulTopGen (b : he.Corner) :
    ((b • he.smulTopGen : ↥(e • (⊤ : Submodule ℤ A))) : A) = b.1 := by
  rw [Corner.coe_smul, coe_smulTopGen, smul_eq_mul, he.corner_val_mul]

@[simp] theorem smulTopGen_eq_zero_iff : he.smulTopGen = 0 ↔ e = 0 := by
  rw [Subtype.ext_iff, coe_smulTopGen, ZeroMemClass.coe_zero]

@[simp] theorem smulTopToCorner_smulTopGen : he.smulTopToCorner he.smulTopGen = 1 :=
  Subtype.ext <| by simp [he.eq]

@[simp] theorem smulTopMulRight_coe_smulTopGen (x : ↥(e • (⊤ : Submodule ℤ A))) :
    he.smulTopMulRight (x : A) he.smulTopGen = x :=
  Subtype.ext <| by
    rw [coe_smulTopMulRight_apply, coe_smulTopGen, ← smul_eq_mul,
      he.smul_eq_self_of_mem_smul_top x.2]

@[simp] theorem smulTopMulRight_idem_apply (x : ↥(e • (⊤ : Submodule ℤ A))) :
    he.smulTopMulRight e x = he.smulTopToCorner x • he.smulTopGen :=
  Subtype.ext <| by
    rw [coe_smulTopMulRight_apply, smul_smulTopGen, val_smulTopToCorner_apply]

/-- Canonical embedding of the corner ring `he.Corner` into `e • (⊤ : Submodule ℤ A)` as left
`he.Corner`-modules. -/
@[expose]
def cornerToSmulTop : he.Corner →ₗ[he.Corner] ↥(e • (⊤ : Submodule ℤ A)) where
  toFun b := ⟨b.1, he.mem_smul_top_iff_smul_eq_self.mpr (he.mul_corner_val b)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem coe_cornerToSmulTop_apply (b : he.Corner) :
    (cornerToSmulTop he b : A) = b.1 := rfl

/-- `cornerToSmulTop` is injective. -/
theorem cornerToSmulTop_injective : Function.Injective (cornerToSmulTop he) :=
  fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(e • (⊤ : Submodule ℤ A)) → A) h)

end CornerRingPiece

section CornerFunctor

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)
  {M : Type v} {N : Type w} {P : Type*}
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]

/-- Promotion of `TauCeti.smulTopMap ℤ e f` to an `he.Corner`-linear map
`↥(e • (⊤ : Submodule ℤ M)) →ₗ[he.Corner] ↥(e • (⊤ : Submodule ℤ N))`. -/
@[expose]
def smulTopLinearMap (f : M →ₗ[A] N) :
    ↥(e • (⊤ : Submodule ℤ M)) →ₗ[he.Corner] ↥(e • (⊤ : Submodule ℤ N)) where
  toFun x := TauCeti.smulTopMap ℤ e f x
  map_add' x y := (TauCeti.smulTopMap ℤ e f).map_add x y
  map_smul' b x := Subtype.ext <| by
    simp [TauCeti.coe_smulTopMap_apply, Corner.coe_smul, map_smul]

/-- Definitional formula for `PaperLib.IsIdempotentElem.smulTopLinearMap`. -/
theorem smulTopLinearMap_def (f : M →ₗ[A] N) :
    ⇑(smulTopLinearMap he f) = ⇑(TauCeti.smulTopMap ℤ e f) := rfl

@[simp, grind =] theorem coe_smulTopLinearMap_apply (f : M →ₗ[A] N)
    (x : ↥(e • (⊤ : Submodule ℤ M))) :
    (smulTopLinearMap he f x : N) = f (x : M) := TauCeti.coe_smulTopMap_apply e f x

@[simp] theorem smulTopLinearMap_id :
    smulTopLinearMap he (LinearMap.id : M →ₗ[A] M) = LinearMap.id := by ext x; simp

@[simp] theorem smulTopLinearMap_comp (g : N →ₗ[A] P) (f : M →ₗ[A] N) :
    smulTopLinearMap he (g.comp f) = (smulTopLinearMap he g).comp (smulTopLinearMap he f) := by
  ext x; simp

@[simp] theorem smulTopLinearMap_zero : smulTopLinearMap he (0 : M →ₗ[A] N) = 0 := by ext x; simp

@[simp] theorem smulTopLinearMap_add (f g : M →ₗ[A] N) :
    smulTopLinearMap he (f + g) = smulTopLinearMap he f + smulTopLinearMap he g := by ext x; simp

/-- An `A`-linear equivalence `M ≃ₗ[A] N` induces an `he.Corner`-linear equivalence between
`e • M` and `e • N`. -/
@[expose]
def smulTopLinearEquiv (φ : M ≃ₗ[A] N) :
    ↥(e • (⊤ : Submodule ℤ M)) ≃ₗ[he.Corner] ↥(e • (⊤ : Submodule ℤ N)) where
  __ := smulTopLinearMap he φ.toLinearMap
  invFun := smulTopLinearMap he φ.symm.toLinearMap
  left_inv x := Subtype.ext <| by simp [coe_smulTopLinearMap_apply]
  right_inv y := Subtype.ext <| by simp [coe_smulTopLinearMap_apply]

@[simp, grind =] theorem coe_smulTopLinearEquiv_apply (φ : M ≃ₗ[A] N)
    (x : ↥(e • (⊤ : Submodule ℤ M))) :
    (smulTopLinearEquiv he φ x : N) = φ (x : M) :=
  coe_smulTopLinearMap_apply he φ.toLinearMap x

@[simp, grind =] theorem coe_smulTopLinearEquiv_symm_apply (φ : M ≃ₗ[A] N)
    (y : ↥(e • (⊤ : Submodule ℤ N))) :
    ((smulTopLinearEquiv he φ).symm y : M) = φ.symm (y : N) :=
  coe_smulTopLinearMap_apply he φ.symm.toLinearMap y

/-- Exactness (left): `smulTopLinearMap` preserves injectivity. -/
theorem smulTopLinearMap_injective {f : M →ₗ[A] N} (hf : Function.Injective f) :
    Function.Injective (smulTopLinearMap he f) :=
  fun _ _ h ↦ Subtype.ext <| hf <| by
    simpa only [coe_smulTopLinearMap_apply] using
      congrArg (Subtype.val : ↥(e • (⊤ : Submodule ℤ N)) → N) h

/-- Exactness (right): `smulTopLinearMap` preserves surjectivity. -/
theorem smulTopLinearMap_surjective {f : M →ₗ[A] N} (hf : Function.Surjective f) :
    Function.Surjective (smulTopLinearMap he f) := fun y ↦ by
  obtain ⟨m, hm⟩ := hf y.1
  refine ⟨⟨e • m, Submodule.smul_mem_pointwise_smul m e ⊤ trivial⟩, Subtype.ext ?_⟩
  rw [coe_smulTopLinearMap_apply, map_smul, hm, he.smul_eq_self_of_mem_smul_top y.2]

/-- Given an `A`-submodule `Q` of `M`, the `he.Corner`-submodule `e • Q` of
`↥(e • (⊤ : Submodule ℤ M))`. -/
@[expose]
def smulSubmodule (Q : Submodule A M) : Submodule he.Corner ↥(e • (⊤ : Submodule ℤ M)) where
  carrier := {x | (x : M) ∈ Q}
  zero_mem' := Q.zero_mem
  add_mem' hx hy := Q.add_mem hx hy
  smul_mem' b _ hx := Q.smul_mem b.1 hx

@[simp, grind =] theorem mem_smulSubmodule_iff {Q : Submodule A M}
    {x : ↥(e • (⊤ : Submodule ℤ M))} : x ∈ smulSubmodule he Q ↔ (x : M) ∈ Q := Iff.rfl

/-- As a `ℤ`-submodule of `M`, `smulSubmodule he Q` coincides with `e • (Q.restrictScalars ℤ)`. -/
theorem map_subtype_smulSubmodule (Q : Submodule A M) :
    ((smulSubmodule he Q).restrictScalars ℤ).map (e • (⊤ : Submodule ℤ M)).subtype =
      e • Q.restrictScalars ℤ := by
  ext m
  simp only [Submodule.mem_map, Submodule.coe_subtype, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨x, hxQ, h⟩ ↦ ⟨x.1, hxQ, h ▸ he.smul_eq_self_of_mem_smul_top x.2⟩,
    fun ⟨q, hqQ, h⟩ ↦ ⟨⟨e • q, Submodule.smul_mem_pointwise_smul q e ⊤ trivial⟩,
      Q.smul_mem e hqQ, h⟩⟩

@[simp] theorem smulSubmodule_bot : smulSubmodule he (⊥ : Submodule A M) = ⊥ := by
  ext x; simp only [mem_smulSubmodule_iff, Submodule.mem_bot, ZeroMemClass.coe_eq_zero]

@[simp] theorem smulSubmodule_top : smulSubmodule he (⊤ : Submodule A M) = ⊤ := by ext x; simp

/-- Monotonicity of `PaperLib.IsIdempotentElem.smulSubmodule`. -/
theorem smulSubmodule_mono {Q₁ Q₂ : Submodule A M} (h : Q₁ ≤ Q₂) :
    smulSubmodule he Q₁ ≤ smulSubmodule he Q₂ := fun _ hx ↦ h hx

@[simp] theorem smulSubmodule_inf (Q₁ Q₂ : Submodule A M) :
    smulSubmodule he (Q₁ ⊓ Q₂) = smulSubmodule he Q₁ ⊓ smulSubmodule he Q₂ := by ext x; simp

@[simp] theorem smulSubmodule_sup (Q₁ Q₂ : Submodule A M) :
    smulSubmodule he (Q₁ ⊔ Q₂) = smulSubmodule he Q₁ ⊔ smulSubmodule he Q₂ := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (smulSubmodule_mono he le_sup_left)
    (smulSubmodule_mono he le_sup_right))
  obtain ⟨q₁, hq₁, q₂, hq₂, hsum⟩ := Submodule.mem_sup.mp hx
  refine Submodule.mem_sup.mpr ⟨⟨e • q₁, Submodule.smul_mem_pointwise_smul q₁ e ⊤ trivial⟩,
    Q₁.smul_mem e hq₁, ⟨e • q₂, Submodule.smul_mem_pointwise_smul q₂ e ⊤ trivial⟩,
    Q₂.smul_mem e hq₂, Subtype.ext ?_⟩
  change e • q₁ + e • q₂ = (x : M)
  rw [← smul_add, hsum, he.smul_eq_self_of_mem_smul_top x.2]

/-- Complemented `A`-submodules induce complemented `he.Corner`-submodules under
`smulSubmodule`. -/
theorem isCompl_smulSubmodule {Q₁ Q₂ : Submodule A M} (h : IsCompl Q₁ Q₂) :
    IsCompl (smulSubmodule he Q₁) (smulSubmodule he Q₂) :=
  ⟨disjoint_iff.mpr (by rw [← smulSubmodule_inf he, h.inf_eq_bot, smulSubmodule_bot he]),
    codisjoint_iff.mpr (by rw [← smulSubmodule_sup he, h.sup_eq_top, smulSubmodule_top he])⟩

@[simp] theorem ker_smulTopLinearMap (f : M →ₗ[A] N) :
    LinearMap.ker (smulTopLinearMap he f) = smulSubmodule he (LinearMap.ker f) := by
  ext x; simp only [LinearMap.mem_ker, mem_smulSubmodule_iff, Subtype.ext_iff,
    coe_smulTopLinearMap_apply, ZeroMemClass.coe_zero]

@[simp] theorem range_smulTopLinearMap (f : M →ₗ[A] N) :
    LinearMap.range (smulTopLinearMap he f) = smulSubmodule he (LinearMap.range f) := by
  ext y; simp only [LinearMap.mem_range, mem_smulSubmodule_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, hx ▸ (coe_smulTopLinearMap_apply he f x).symm⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  refine ⟨⟨e • m, Submodule.smul_mem_pointwise_smul m e ⊤ trivial⟩, Subtype.ext ?_⟩
  rw [coe_smulTopLinearMap_apply, map_smul, hm, he.smul_eq_self_of_mem_smul_top y.2]

/-- Exactness of `T_e`: if `range f = ker g`, then `range (T_e f) = ker (T_e g)`. -/
theorem range_smulTopLinearMap_eq_ker {f : M →ₗ[A] N} {g : N →ₗ[A] P}
    (h : LinearMap.range f = LinearMap.ker g) :
    LinearMap.range (smulTopLinearMap he f) = LinearMap.ker (smulTopLinearMap he g) := by
  rw [range_smulTopLinearMap, ker_smulTopLinearMap, h]

/-- Canonical `he.Corner`-linear isomorphism `e • (M ⧸ Q) ≃ₗ[he.Corner] (e • M) ⧸ (e • Q)`. -/
@[expose]
noncomputable def smulQuotientLinearEquiv (Q : Submodule A M) :
    ↥(e • (⊤ : Submodule ℤ (M ⧸ Q))) ≃ₗ[he.Corner]
      (↥(e • (⊤ : Submodule ℤ M)) ⧸ smulSubmodule he Q) :=
  ((Submodule.quotEquivOfEq (smulSubmodule he Q) (LinearMap.ker (smulTopLinearMap he Q.mkQ))
      (by rw [ker_smulTopLinearMap he, Q.ker_mkQ])).trans
    ((smulTopLinearMap he Q.mkQ).quotKerEquivOfSurjective
      (smulTopLinearMap_surjective he Q.mkQ_surjective))).symm

@[simp] theorem smulQuotientLinearEquiv_symm_apply_mk (Q : Submodule A M)
    (x : ↥(e • (⊤ : Submodule ℤ M))) :
    (smulQuotientLinearEquiv he Q).symm (Submodule.Quotient.mk x) =
      smulTopLinearMap he Q.mkQ x := rfl

@[simp] theorem smulQuotientLinearEquiv_apply_smulTopLinearMap (Q : Submodule A M)
    (x : ↥(e • (⊤ : Submodule ℤ M))) :
    smulQuotientLinearEquiv he Q (smulTopLinearMap he Q.mkQ x) = Submodule.Quotient.mk x := by
  rw [← smulQuotientLinearEquiv_symm_apply_mk, LinearEquiv.apply_symm_apply]

/-- Given an `he.Corner`-submodule `U` of `e • M`, the largest `A`-submodule of `M` whose
`e`-corner equals `U`. -/
@[expose]
def liftSmulSubmodule (U : Submodule he.Corner ↥(e • (⊤ : Submodule ℤ M))) : Submodule A M where
  carrier := {m : M |
    ∀ a : A, ⟨e • (a • m), TauCeti.smul_mem_smul_top_of_mul_eq_self he.eq (a • m)⟩ ∈ U}
  zero_mem' a := by convert U.zero_mem using 1; exact Subtype.ext (by simp)
  add_mem' {x y} hx hy a := by
    convert U.add_mem (hx a) (hy a) using 1; exact Subtype.ext (by simp [smul_add])
  smul_mem' r x hx a := by convert hx (a * r) using 1; exact Subtype.ext (by simp [mul_smul])

theorem mem_liftSmulSubmodule_iff (U : Submodule he.Corner ↥(e • (⊤ : Submodule ℤ M)))
    {m : M} : m ∈ liftSmulSubmodule he U ↔
      ∀ a : A, ⟨e • (a • m), TauCeti.smul_mem_smul_top_of_mul_eq_self he.eq (a • m)⟩ ∈ U := Iff.rfl

@[simp] theorem smulSubmodule_liftSmulSubmodule
    (U : Submodule he.Corner ↥(e • (⊤ : Submodule ℤ M))) :
    smulSubmodule he (liftSmulSubmodule he U) = U := by
  ext u; rw [mem_smulSubmodule_iff, mem_liftSmulSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun hu a ↦ ?_⟩
  · convert h 1 using 1; exact Subtype.ext (by simp [he.smul_eq_self_of_mem_smul_top u.2])
  · convert U.smul_mem (he.compress a) hu using 1
    exact Subtype.ext (by simp [Corner.coe_smul, mul_smul, he.smul_eq_self_of_mem_smul_top u.2])

/-- Taking `e • -` of the `A`-span of an `he.Corner`-submodule `U` of `e • M` recovers `U`. -/
theorem smulSubmodule_span_coe (U : Submodule he.Corner ↥(e • (⊤ : Submodule ℤ M))) :
    smulSubmodule he (Submodule.span A (Subtype.val '' (U : Set ↥(e • (⊤ : Submodule ℤ M))))) =
      U := by
  refine le_antisymm ?_ fun u hu ↦ by
    rw [mem_smulSubmodule_iff]; exact Submodule.subset_span ⟨u, hu, rfl⟩
  have hle : Submodule.span A (Subtype.val '' (U : Set ↥(e • (⊤ : Submodule ℤ M)))) ≤
      liftSmulSubmodule he U := Submodule.span_le.mpr fun _ ⟨u, hu, hru⟩ ↦ hru ▸ by
    change (u : M) ∈ liftSmulSubmodule he U
    rwa [← mem_smulSubmodule_iff he, smulSubmodule_liftSmulSubmodule he]
  exact (smulSubmodule_mono he hle).trans (smulSubmodule_liftSmulSubmodule he U).le

end CornerFunctor

/-! ### Section 2: Functoriality and adjunction for coinduction `Hom_{eAe}(eA, N)` -/

section CoindAdjunction

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)

/-- Functoriality of coinduction `N ↦ (eA →ₗ[he.Corner] N)` as an `A`-linear map. -/
@[expose]
def smulTopCoindMap {N₁ : Type v} {N₂ : Type w} [AddCommGroup N₁] [Module he.Corner N₁]
    [AddCommGroup N₂] [Module he.Corner N₂] (g : N₁ →ₗ[he.Corner] N₂) :
    (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N₁) →ₗ[A]
      (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N₂) where
  toFun f := g.comp f
  map_add' f₁ f₂ := LinearMap.comp_add f₁ f₂ g
  map_smul' _ _ := rfl

@[simp, grind =] theorem smulTopCoindMap_apply {N₁ : Type v} {N₂ : Type w} [AddCommGroup N₁]
    [Module he.Corner N₁] [AddCommGroup N₂] [Module he.Corner N₂] (g : N₁ →ₗ[he.Corner] N₂)
    (f : ↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N₁) (x : ↥(e • (⊤ : Submodule ℤ A))) :
    smulTopCoindMap he g f x = g (f x) := rfl

@[simp] theorem smulTopCoindMap_id {N : Type v} [AddCommGroup N] [Module he.Corner N] :
    smulTopCoindMap he (LinearMap.id : N →ₗ[he.Corner] N) = LinearMap.id := by ext f x; simp

@[simp] theorem smulTopCoindMap_comp {N₁ N₂ N₃ : Type*} [AddCommGroup N₁] [Module he.Corner N₁]
    [AddCommGroup N₂] [Module he.Corner N₂] [AddCommGroup N₃] [Module he.Corner N₃]
    (h : N₂ →ₗ[he.Corner] N₃) (g : N₁ →ₗ[he.Corner] N₂) :
    smulTopCoindMap he (h.comp g) = (smulTopCoindMap he h).comp (smulTopCoindMap he g) := by
  ext f x; simp

/-- `smulTopCoindMap` preserves injectivity. -/
theorem smulTopCoindMap_injective {N₁ : Type v} {N₂ : Type w} [AddCommGroup N₁]
    [Module he.Corner N₁] [AddCommGroup N₂] [Module he.Corner N₂]
    {g : N₁ →ₗ[he.Corner] N₂} (hg : Function.Injective g) :
    Function.Injective (smulTopCoindMap he g) :=
  fun _ _ h ↦ LinearMap.ext fun x ↦ hg (LinearMap.congr_fun h x)

/-- Adjunction equivalence between `↥(e • (⊤ : Submodule ℤ M)) →ₗ[he.Corner] N` and
`M →ₗ[A] (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N)`. -/
@[expose]
def smulTopAdjEquiv (M : Type v) (N : Type w) [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module he.Corner N] :
    (↥(e • (⊤ : Submodule ℤ M)) →ₗ[he.Corner] N) ≃ₗ[ℤ]
      (M →ₗ[A] (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N)) where
  toFun φ := (smulTopCoindMap he φ).comp (he.smulTopActionHom M)
  invFun ψ :=
    { toFun := fun x ↦ ψ (x : M) he.smulTopGen
      map_add' := fun x y ↦ by simp [map_add]
      map_smul' := fun b x ↦ by
        have hmul : he.smulTopMulRight b.1 he.smulTopGen = b • he.smulTopGen :=
          Subtype.ext <| by simp [he.mul_corner_val]
        simp [Corner.coe_smul, map_smul, smul_smulTop_linearMap_apply, hmul] }
  map_add' _ _ := by ext m x; simp
  map_smul' _ _ := by ext m x; simp
  left_inv φ := by
    ext x
    have hx : he.smulTopActionHom M (x : M) he.smulTopGen = x := Subtype.ext <| by
      rw [coe_smulTopActionHom_apply_apply, coe_smulTopGen, he.smul_eq_self_of_mem_smul_top x.2]
    simp [hx]
  right_inv ψ := by
    ext m ea
    simp only [LinearMap.coe_comp, Function.comp_apply, smulTopCoindMap_apply, LinearMap.coe_mk,
      AddHom.coe_mk, coe_smulTopActionHom_apply_apply]
    rw [map_smul, smul_smulTop_linearMap_apply, smulTopMulRight_coe_smulTopGen]

@[simp, grind =] theorem smulTopAdjEquiv_apply {M : Type v} {N : Type w} [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module he.Corner N]
    (φ : ↥(e • (⊤ : Submodule ℤ M)) →ₗ[he.Corner] N) (m : M) (ea : ↥(e • (⊤ : Submodule ℤ A))) :
    smulTopAdjEquiv he M N φ m ea = φ (he.smulTopActionHom M m ea) := rfl

@[simp, grind =] theorem smulTopAdjEquiv_symm_apply {M : Type v} {N : Type w} [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module he.Corner N]
    (ψ : M →ₗ[A] (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N))
    (x : ↥(e • (⊤ : Submodule ℤ M))) :
    (smulTopAdjEquiv he M N).symm ψ x = ψ (x : M) he.smulTopGen := rfl

end CoindAdjunction

/-! ### Section 3: Counit formula and evaluation submodule -/

section CounitAndEval

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)
  {N : Type v} [AddCommGroup N] [Module he.Corner N]

/-- For every `f : eA →ₗ[he.Corner] N`, `e • f` is the image of `f he.smulTopGen` under the
inverse counit `(he.smulTopCoindEquiv N).symm`. -/
theorem smul_eq_smulTopCoindEquiv_symm (f : ↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N) :
    e • f = ((he.smulTopCoindEquiv N).symm (f he.smulTopGen)).1 := by
  ext x
  rw [smul_smulTop_linearMap_apply, smulTopMulRight_idem_apply, map_smul,
    smulTopCoindEquiv_symm_apply_coe_apply]

/-- Evaluation submodule `X(e) = {f he.smulTopGen | f ∈ X}` of `N` for an `A`-submodule `X` of
`eA →ₗ[he.Corner] N`. -/
@[expose]
def evalSubmodule (X : Submodule A (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N)) :
    Submodule he.Corner N where
  carrier := {n : N | ∃ f ∈ X, f he.smulTopGen = n}
  zero_mem' := ⟨0, X.zero_mem, rfl⟩
  add_mem' := by rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f + g, X.add_mem hf hg, rfl⟩
  smul_mem' := by
    rintro b _ ⟨f, hf, rfl⟩
    refine ⟨b.1 • f, X.smul_mem b.1 hf, ?_⟩
    have hmul : he.smulTopMulRight b.1 he.smulTopGen = b • he.smulTopGen :=
      Subtype.ext <| by simp [he.mul_corner_val]
    rw [smul_smulTop_linearMap_apply, hmul, map_smul]

theorem mem_evalSubmodule_iff
    {X : Submodule A (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N)} {n : N} :
    n ∈ evalSubmodule he X ↔ ∃ f ∈ X, f he.smulTopGen = n := Iff.rfl

private theorem exists_smul_eval_ne_zero
    {X : Submodule A (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N)} (hX : X ≠ ⊥) :
    ∃ f ∈ X, ∃ a : A, (a • f) he.smulTopGen ≠ 0 := by
  obtain ⟨f, hfX, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
  have hne : ∃ x : ↥(e • (⊤ : Submodule ℤ A)), f x ≠ 0 := by
    by_contra hall; push Not at hall; exact hf0 (LinearMap.ext hall)
  obtain ⟨x, hx⟩ := hne
  exact ⟨f, hfX, x.1, by simpa [smul_smulTop_linearMap_apply] using hx⟩

/-- If `X : Submodule A (eA →ₗ[he.Corner] N)` is nonzero, then `evalSubmodule he X` is nonzero. -/
theorem evalSubmodule_ne_bot {X : Submodule A (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N)}
    (hX : X ≠ ⊥) : evalSubmodule he X ≠ ⊥ := by
  obtain ⟨f, hfX, a, ha⟩ := exists_smul_eval_ne_zero he hX
  exact (Submodule.ne_bot_iff _).mpr ⟨_, ⟨a • f, X.smul_mem a hfX, rfl⟩, ha⟩

/-- If `X : Submodule A (eA →ₗ[he.Corner] N)` is nonzero, then `smulSubmodule he X ≠ ⊥`. -/
theorem smulSubmodule_ne_bot_of_ne_bot
    {X : Submodule A (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N)} (hX : X ≠ ⊥) :
    smulSubmodule he X ≠ ⊥ := by
  obtain ⟨f, hfX, a, ha⟩ := exists_smul_eval_ne_zero he hX
  refine (Submodule.ne_bot_iff _).mpr
    ⟨⟨e • (a • f), Submodule.smul_mem_pointwise_smul (a • f) e ⊤ trivial⟩,
      X.smul_mem e (X.smul_mem a hfX), fun h0 ↦ ha ?_⟩
  have hev := LinearMap.congr_fun (congrArg Subtype.val h0) he.smulTopGen
  rwa [smul_smulTop_linearMap_apply, smulTopMulRight_idem_apply, smulTopToCorner_smulTopGen,
    one_smul, ZeroMemClass.coe_zero, LinearMap.zero_apply] at hev

/-- If `X : Submodule A (eA →ₗ[he.Corner] N)` is nonzero, then `e • (X.restrictScalars ℤ) ≠ ⊥`. -/
theorem smul_submodule_ne_bot {X : Submodule A (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N)}
    (hX : X ≠ ⊥) : e • (X.restrictScalars ℤ) ≠ ⊥ := fun hbot ↦
  smulSubmodule_ne_bot_of_ne_bot he hX <| (Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext <| by
    have hmem : (x : ↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N) ∈ e • X.restrictScalars ℤ := by
      rw [← map_subtype_smulSubmodule he X]; exact ⟨x, hx, rfl⟩
    rwa [hbot, Submodule.mem_bot] at hmem

end CounitAndEval

/-! ### Section 4: Simple-submodule lifting and essential socle preservation -/

section EssentialSocle

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)
  {N : Type v} [AddCommGroup N] [Module he.Corner N]

/-- If `S₀` is a simple `he.Corner`-submodule of `N` contained in `evalSubmodule he H`, then `H`
contains a simple `A`-submodule. -/
theorem exists_isSimpleModule_le_of_isSimpleModule_le_evalSubmodule
    {H : Submodule A (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N)} {S₀ : Submodule he.Corner N}
    (hS₀ : IsSimpleModule he.Corner S₀) (hS₀H : S₀ ≤ evalSubmodule he H) :
    ∃ S : Submodule A (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N),
      IsSimpleModule A S ∧ S ≤ H := by
  let CoS₀ := ↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] S₀
  let S : Submodule A CoS₀ := sInf {X : Submodule A CoS₀ | X ≠ ⊥}
  let ι := {X : Submodule A CoS₀ // X ≠ ⊥}
  let P := ∀ X : ι, CoS₀ ⧸ X.1
  let φ : CoS₀ →ₗ[A] P := LinearMap.pi fun X ↦ X.1.mkQ
  have hkerφ : LinearMap.ker φ = S := by
    ext f
    simp only [φ, S, LinearMap.mem_ker, Submodule.mem_sInf, Set.mem_ofPred_eq]
    exact ⟨fun h X hX ↦ (Submodule.Quotient.mk_eq_zero X).mp (congrFun h ⟨X, hX⟩),
      fun h ↦ funext fun X ↦ (Submodule.Quotient.mk_eq_zero X.1).mpr (h X.1 X.2)⟩
  have hsubQuot : ∀ X : ι, Subsingleton ↥(e • (⊤ : Submodule ℤ (CoS₀ ⧸ X.1))) := fun X ↦ by
    have hSimp : IsSimpleModule he.Corner ↥(e • (⊤ : Submodule ℤ CoS₀)) :=
      (LinearEquiv.isSimpleModule_iff (he.smulTopCoindEquiv S₀)).mpr hS₀
    have htop : smulSubmodule he X.1 = ⊤ :=
      (@IsSimpleOrder.eq_bot_or_eq_top _ _ _ hSimp.toIsSimpleOrder
        (smulSubmodule he X.1)).resolve_left (smulSubmodule_ne_bot_of_ne_bot he X.2)
    have : Subsingleton (↥(e • (⊤ : Submodule ℤ CoS₀)) ⧸ smulSubmodule he X.1) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    exact (smulQuotientLinearEquiv he X.1).toEquiv.subsingleton
  have hsubP : Subsingleton ↥(e • (⊤ : Submodule ℤ P)) :=
    ⟨fun u v ↦ Subtype.ext <| funext fun X ↦ by
      have : Subsingleton ↥(e • (⊤ : Submodule ℤ (CoS₀ ⧸ X.1))) := hsubQuot X
      exact congrArg Subtype.val (Subsingleton.elim
        (⟨u.1 X, he.mem_smul_top_iff_smul_eq_self.mpr
          (congrFun (he.smul_eq_self_of_mem_smul_top u.2) X)⟩ :
          ↥(e • (⊤ : Submodule ℤ (CoS₀ ⧸ X.1))))
        ⟨v.1 X, he.mem_smul_top_iff_smul_eq_self.mpr
          (congrFun (he.smul_eq_self_of_mem_smul_top v.2) X)⟩)⟩
  have hntS₀ : Nontrivial S₀ := hS₀.nontrivial
  have hSne : S ≠ ⊥ := fun hSbot ↦ by
    have hφinj : Function.Injective φ := fun f g hfg ↦ sub_eq_zero.mp <| by
      have hmem : f - g ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker, map_sub, hfg]; exact funext fun X ↦ sub_self (φ g X)
      rwa [hkerφ, hSbot, Submodule.mem_bot] at hmem
    have : Subsingleton ↥(e • (⊤ : Submodule ℤ CoS₀)) :=
      ⟨fun u v ↦ Subtype.ext <| hφinj <| congrArg Subtype.val <| Subsingleton.elim
        (⟨φ u.1, he.mem_smul_top_iff_smul_eq_self.mpr <| by
          rw [← map_smul, he.smul_eq_self_of_mem_smul_top u.2]⟩ : ↥(e • (⊤ : Submodule ℤ P)))
        ⟨φ v.1, he.mem_smul_top_iff_smul_eq_self.mpr <| by
          rw [← map_smul, he.smul_eq_self_of_mem_smul_top v.2]⟩⟩
    have : Subsingleton S₀ := (he.smulTopCoindEquiv S₀).symm.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton S₀
  have hSsimple : IsSimpleModule A S := by
    rw [isSimpleModule_iff]
    have hntS : Nontrivial (Submodule A S) := ⟨⟨⊥, ⊤, fun hbt ↦ hSne <| by
      simpa using (congrArg (Submodule.map S.subtype) hbt).symm⟩⟩
    exact ⟨fun Y ↦ if hY : Y.map S.subtype = ⊥ then
        Or.inl (Submodule.map_injective_of_injective S.subtype_injective (by simpa using hY))
      else Or.inr (Submodule.map_injective_of_injective S.subtype_injective <| by
        rw [Submodule.map_subtype_top]
        exact le_antisymm (Submodule.map_subtype_le S Y) (sInf_le hY))⟩
  obtain ⟨x, hx0⟩ := exists_ne (0 : S₀)
  obtain ⟨h, hhH, hhx⟩ := (mem_evalSubmodule_iff he).mp (hS₀H x.2)
  have heh_mem : ∀ y : ↥(e • (⊤ : Submodule ℤ A)), (e • h) y ∈ S₀ := fun y ↦ by
    rw [smul_smulTop_linearMap_apply, smulTopMulRight_idem_apply, map_smul, hhx]
    exact S₀.smul_mem (he.smulTopToCorner y) x.2
  let k : CoS₀ :=
    { toFun := fun y ↦ ⟨(e • h) y, heh_mem y⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add (e • h) y₁ y₂)
      map_smul' := fun b y ↦ Subtype.ext (map_smul (e • h) b y) }
  have hk_map : smulTopCoindMap he S₀.subtype k = e • h := LinearMap.ext fun _ ↦ rfl
  have hk_ne : k ≠ 0 := fun hk0 ↦ hx0 <| Subtype.ext <| by
    have h0 := LinearMap.congr_fun (congrArg (smulTopCoindMap he S₀.subtype) hk0) he.smulTopGen
    rw [hk_map, map_zero, LinearMap.zero_apply, smul_smulTop_linearMap_apply] at h0
    have hegen : he.smulTopMulRight e he.smulTopGen = he.smulTopGen := Subtype.ext (by simp)
    rwa [hegen, hhx] at h0
  refine ⟨S.map (smulTopCoindMap he S₀.subtype),
    (LinearEquiv.isSimpleModule_iff
      (S.equivMapOfInjective _ (smulTopCoindMap_injective he S₀.subtype_injective)).symm).mpr
      hSsimple, ?_⟩
  refine (Submodule.map_mono (sInf_le (Submodule.span_singleton_eq_bot.not.mpr hk_ne))).trans ?_
  rw [Submodule.map_span, Set.image_singleton, hk_map, Submodule.span_singleton_le_iff_mem]
  exact H.smul_mem e hhH

/-- If `N` has essential socle over `he.Corner`, then `eA →ₗ[he.Corner] N` has essential socle
over `A`. -/
theorem isEssential_socle_smulTopLinearMap (hN : TauCeti.IsEssential (TauCeti.socle he.Corner N)) :
    TauCeti.IsEssential (TauCeti.socle A (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N)) := by
  rw [TauCeti.isEssential_iff]
  intro H hH
  by_contra hHne
  have hinfNe : TauCeti.socle he.Corner N ⊓ evalSubmodule he H ≠ ⊥ := fun hbot ↦
    (evalSubmodule_ne_bot he hHne) (TauCeti.isEssential_iff.mp hN _ hbot)
  obtain ⟨n, ⟨hnSoc, hnEv⟩, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinfNe
  have : IsSemisimpleModule he.Corner (Submodule.span he.Corner {n}) :=
    TauCeti.le_socle_iff_isSemisimpleModule.mp ((Submodule.span_singleton_le_iff_mem _ _).mpr hnSoc)
  obtain ⟨S₀, hS₀le, hS₀⟩ := (IsSemisimpleModule.eq_bot_or_exists_simple_le
    (Submodule.span he.Corner {n} : Submodule he.Corner N)).resolve_left
    (Submodule.span_singleton_eq_bot.not.mpr hn0)
  obtain ⟨S, hS, hSH⟩ := exists_isSimpleModule_le_of_isSimpleModule_le_evalSubmodule he hS₀
    (hS₀le.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr hnEv))
  have hSbot : S ≤ TauCeti.socle A (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N) ⊓ H :=
    le_inf (TauCeti.le_socle hS) hSH
  rw [hH, le_bot_iff] at hSbot
  exact (S.nontrivial_iff_ne_bot.mp hS.nontrivial) hSbot

end EssentialSocle

end IsIdempotentElem

/-! ### Section 5: Semiartinian ascent, descent, and corner Dickson splitting -/

namespace Module

section EssentialSoclePi

variable {R : Type u} [Ring R]

/-- If `M₁` and `M₂` have essential socles over `R`, then so does `M₁ × M₂`. -/
theorem isEssential_socle_prod {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (h₁ : TauCeti.IsEssential (TauCeti.socle R M₁))
    (h₂ : TauCeti.IsEssential (TauCeti.socle R M₂)) :
    TauCeti.IsEssential (TauCeti.socle R (M₁ × M₂)) := by
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  rintro ⟨x₁, x₂⟩ hx
  by_cases hx₁ : x₁ = 0
  · obtain ⟨r, hrSoc, hr0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp h₂ x₂
      fun h0 ↦ hx (Prod.ext hx₁ h0)
    exact ⟨r, TauCeti.mem_socle_prod_iff.mpr ⟨by simp [hx₁], hrSoc⟩,
      fun h0 ↦ hr0 (congrArg Prod.snd h0)⟩
  · obtain ⟨r₁, hr₁Soc, hr₁0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp h₁ x₁ hx₁
    by_cases hr₁₂ : r₁ • x₂ ∈ TauCeti.socle R M₂
    · exact ⟨r₁, TauCeti.mem_socle_prod_iff.mpr ⟨hr₁Soc, hr₁₂⟩,
        fun h0 ↦ hr₁0 (congrArg Prod.fst h0)⟩
    · obtain ⟨r₂, hr₂Soc, hr₂0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp h₂ (r₁ • x₂)
        fun h0 ↦ hr₁₂ (h0 ▸ Submodule.zero_mem _)
      exact ⟨r₂ * r₁, TauCeti.mem_socle_prod_iff.mpr
        ⟨by rw [mul_smul]; exact (TauCeti.socle R M₁).smul_mem r₂ hr₁Soc,
          by rwa [mul_smul]⟩,
        fun h0 ↦ hr₂0 (by simpa [mul_smul] using congrArg Prod.snd h0)⟩

/-- If every factor of a finite product of `R`-modules has essential socle, then so does the
product. -/
theorem isEssential_socle_pi_of_finite {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, TauCeti.IsEssential (TauCeti.socle R (M i))) :
    TauCeti.IsEssential (TauCeti.socle R (∀ i, M i)) := by
  refine _root_.Module.pi_induction' R
    (fun N _ _ ↦ TauCeti.IsEssential (TauCeti.socle R N))
    (fun N _ _ ↦ TauCeti.IsEssential (TauCeti.socle R N))
    (fun e hN ↦ by rwa [← TauCeti.socle_map_equiv e, TauCeti.isEssential_map_equiv_iff])
    (fun e hN ↦ by rwa [← TauCeti.socle_map_equiv e, TauCeti.isEssential_map_equiv_iff])
    (by rw [Subsingleton.elim (TauCeti.socle R PUnit) ⊤]; exact TauCeti.isEssential_top)
    (fun hA hB ↦ isEssential_socle_prod hA hB) M h

end EssentialSoclePi

section SemiartinianAscent

private theorem socle_ne_bot_of_sum_eq_one {A : Type u} [Ring A] {M : Type v}
    [AddCommGroup M] [Module A M] [Nontrivial M] {ι : Type*} [Fintype ι] {e : ι → A}
    (he : ∀ i, IsIdempotentElem (e i)) (hsum : ∑ i, e i = 1)
    (h : ∀ i, IsSemiartinian (he i).Corner ↥(e i • (⊤ : Submodule ℤ M))) :
    TauCeti.socle A M ≠ ⊥ := by
  let Co i := ↥(e i • (⊤ : Submodule ℤ A)) →ₗ[(he i).Corner] ↥(e i • (⊤ : Submodule ℤ M))
  let Φ : M →ₗ[A] ∀ i, Co i := LinearMap.pi fun i ↦ (he i).smulTopActionHom M
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro m hm
    have he_m : ∀ i, e i • m = 0 := fun i ↦ by
      have hi : ((he i).smulTopActionHom M m (he i).smulTopGen : M) = 0 :=
        congrArg Subtype.val (LinearMap.congr_fun (congrFun hm i) (he i).smulTopGen)
      rwa [_root_.IsIdempotentElem.coe_smulTopActionHom_apply_apply,
        _root_.IsIdempotentElem.coe_smulTopGen] at hi
    calc m = (1 : A) • m := (one_smul A m).symm
      _ = (∑ i, e i) • m := by rw [hsum]
      _ = ∑ i, e i • m := Finset.sum_smul
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ he_m i
  have hEss : TauCeti.IsEssential (TauCeti.socle A (∀ i, Co i)) :=
    isEssential_socle_pi_of_finite fun i ↦
      IsIdempotentElem.isEssential_socle_smulTopLinearMap (he i)
        (have := h i; IsSemiartinian.isEssential_socle)
  have hRangeNe : LinearMap.range Φ ≠ ⊥ := by
    obtain ⟨m, hm0⟩ := exists_ne (0 : M)
    exact (Submodule.ne_bot_iff _).mpr ⟨Φ m, ⟨m, rfl⟩, fun h0 ↦ hm0 (hΦ (by simpa using h0))⟩
  have hInfNe : TauCeti.socle A (∀ i, Co i) ⊓ LinearMap.range Φ ≠ ⊥ := fun hbot ↦
    hRangeNe (TauCeti.isEssential_iff.mp hEss _ hbot)
  have hSocRange : TauCeti.socle A (LinearMap.range Φ) ≠ ⊥ := fun hbot ↦ hInfNe <| by
    have hmap := TauCeti.map_subtype_socle (LinearMap.range Φ)
    rw [hbot, Submodule.map_bot, inf_comm] at hmap; exact hmap.symm
  intro hSocM
  exact hSocRange <| by
    rw [← TauCeti.socle_map_equiv (LinearEquiv.ofInjective Φ hΦ), hSocM, Submodule.map_bot]

/-- If `e : ι → A` is a finite family of idempotents summing to `1` and each `e i • M` is
semiartinian over `(he i).Corner`, then `M` is semiartinian over `A`. -/
theorem isSemiartinian_of_sum_eq_one {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    [Module A M] {ι : Type*} [Fintype ι] {e : ι → A} (he : ∀ i, IsIdempotentElem (e i))
    (hsum : ∑ i, e i = 1)
    (h : ∀ i, IsSemiartinian (he i).Corner ↥(e i • (⊤ : Submodule ℤ M))) :
    IsSemiartinian A M := by
  refine ⟨fun Q hQ ↦ ?_⟩
  have : Nontrivial (M ⧸ Q) := Submodule.Quotient.nontrivial_iff.mpr hQ
  exact socle_ne_bot_of_sum_eq_one he hsum fun i ↦
    have := h i
    IsSemiartinian.of_linearEquiv (IsIdempotentElem.smulQuotientLinearEquiv (he i) Q).symm

end SemiartinianAscent

end Module

namespace IsIdempotentElem

open _root_.IsIdempotentElem

section SemiartinianDescent

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)

/-- If `M` is semiartinian over `A`, then `e • M` is semiartinian over `he.Corner`. -/
theorem isSemiartinian_smul_top {M : Type v} [AddCommGroup M] [Module A M]
    [Module.IsSemiartinian A M] :
    Module.IsSemiartinian he.Corner ↥(e • (⊤ : Submodule ℤ M)) := by
  refine ⟨fun U hU ↦ ?_⟩
  let Q := liftSmulSubmodule he U
  have hQU : smulSubmodule he Q = U := smulSubmodule_liftSmulSubmodule he U
  have hQne : Q ≠ ⊤ := fun htop ↦ hU <| by rw [← hQU, htop, smulSubmodule_top he]
  obtain ⟨y, hySoc, hy0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Module.IsSemiartinian.socle_quotient_ne_bot Q hQne)
  have : IsSemisimpleModule A (Submodule.span A {y}) :=
    TauCeti.le_socle_iff_isSemisimpleModule.mp ((Submodule.span_singleton_le_iff_mem _ _).mpr hySoc)
  obtain ⟨S, -, hS⟩ := (IsSemisimpleModule.eq_bot_or_exists_simple_le
    (Submodule.span A {y} : Submodule A (M ⧸ Q))).resolve_left
    (Submodule.span_singleton_eq_bot.not.mpr hy0)
  have hntS : Nontrivial S := hS.nontrivial
  have hNontrivS : Nontrivial ↥(e • (⊤ : Submodule ℤ S)) := by
    obtain ⟨z, hz0⟩ := exists_ne (0 : S)
    obtain ⟨m, hm⟩ := Q.mkQ_surjective z.1
    have hmNotQ : m ∉ Q := fun hmQ ↦ hz0 (Subtype.ext <| by
      rw [← hm, Q.mkQ_apply, (Submodule.Quotient.mk_eq_zero Q).mpr hmQ]; rfl)
    obtain ⟨a, ha⟩ := not_forall.mp ((mem_liftSmulSubmodule_iff he U).not.mp hmNotQ)
    have hne : e • (a • m) ∉ Q := fun hmem ↦ ha <| by
      convert (mem_liftSmulSubmodule_iff he U).mp hmem 1 using 1
      exact Subtype.ext (by simp [smul_smul, ← mul_assoc, he.eq])
    have hze0 : e • (a • z) ≠ 0 := fun h0 ↦ hne <| (Submodule.Quotient.mk_eq_zero Q).mp <| by
      simpa [← hm, map_smul] using congrArg Subtype.val h0
    exact ⟨⟨⟨e • (a • z), TauCeti.smul_mem_smul_top_of_mul_eq_self he.eq (a • z)⟩, 0,
      fun h0 ↦ hze0 (congrArg Subtype.val h0)⟩⟩
  have hSimpleCorner : IsSimpleModule he.Corner ↥(e • (⊤ : Submodule ℤ S)) := by
    rw [isSimpleModule_iff]
    have hntSub : Nontrivial (Submodule he.Corner ↥(e • (⊤ : Submodule ℤ S))) :=
      ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
    exact ⟨fun W ↦ if hW : W = ⊥ then Or.inl hW else Or.inr <| top_unique fun z _ ↦ by
      obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      have hTopS : Submodule.span A {(w : S)} = ⊤ :=
        hS.span_singleton_eq_top A fun h0 ↦ hw0 (Subtype.ext h0)
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hTopS.symm ▸ Submodule.mem_top :
        (z : S) ∈ Submodule.span A {(w : S)})
      have hzEq : z = he.compress a • w := Subtype.ext <| by
        simp only [Corner.coe_smul, val_compress, mul_smul]
        rw [he.smul_eq_self_of_mem_smul_top w.2, ha, he.smul_eq_self_of_mem_smul_top z.2]
      exact hzEq ▸ W.smul_mem (he.compress a) hwW⟩
  let inc : ↥(e • (⊤ : Submodule ℤ S)) →ₗ[he.Corner] (↥(e • (⊤ : Submodule ℤ M)) ⧸ U) :=
    (Submodule.quotEquivOfEq _ _ hQU).toLinearMap.comp
      ((smulQuotientLinearEquiv he Q).toLinearMap.comp (smulTopLinearMap he S.subtype))
  have hinj : Function.Injective inc :=
    (Submodule.quotEquivOfEq _ _ hQU).injective.comp
      ((smulQuotientLinearEquiv he Q).injective.comp
        (smulTopLinearMap_injective he S.subtype_injective))
  have hSimpleRange : IsSimpleModule he.Corner (LinearMap.range inc) :=
    (LinearEquiv.isSimpleModule_iff (LinearEquiv.ofInjective inc hinj).symm).mpr hSimpleCorner
  exact fun hbot ↦ ((LinearMap.range inc).nontrivial_iff_ne_bot.mp hSimpleRange.nontrivial)
    (le_bot_iff.mp (hbot ▸ TauCeti.le_socle hSimpleRange))

/-- If `A` is a left semiartinian ring, then every corner ring `he.Corner` is left semiartinian. -/
theorem isSemiartinian_corner [Module.IsSemiartinian A A] :
    Module.IsSemiartinian he.Corner he.Corner :=
  have : Module.IsSemiartinian he.Corner ↥(e • (⊤ : Submodule ℤ A)) := isSemiartinian_smul_top he
  Module.IsSemiartinian.of_injective (cornerToSmulTop he) (cornerToSmulTop_injective he)

end SemiartinianDescent

end IsIdempotentElem

namespace CompleteOrthogonalIdempotents

variable {A : Type u} [Ring A] {ι : Type*} [Fintype ι] {e : ι → A}

/-- If `e : ι → A` is a finite complete orthogonal family of idempotents and every `e i • M` is
semiartinian over `(he.idem i).Corner`, then `M` is semiartinian over `A`. -/
theorem isSemiartinian (he : CompleteOrthogonalIdempotents e) {M : Type v} [AddCommGroup M]
    [Module A M] (h : ∀ i, Module.IsSemiartinian (he.idem i).Corner ↥(e i • (⊤ : Submodule ℤ M))) :
    Module.IsSemiartinian A M := Module.isSemiartinian_of_sum_eq_one he.idem he.complete h

/-- `M` is semiartinian over `A` iff each `e i • M` is semiartinian over `(he.idem i).Corner`. -/
theorem isSemiartinian_iff (he : CompleteOrthogonalIdempotents e) {M : Type v} [AddCommGroup M]
    [Module A M] : Module.IsSemiartinian A M ↔
      ∀ i, Module.IsSemiartinian (he.idem i).Corner ↥(e i • (⊤ : Submodule ℤ M)) :=
  ⟨fun _ i ↦ IsIdempotentElem.isSemiartinian_smul_top (he.idem i), fun h ↦ isSemiartinian he h⟩

/-- If every corner ring `(he.idem i).Corner` is left semiartinian, then `A` is too. -/
theorem isSemiartinian_ring (he : CompleteOrthogonalIdempotents e)
    (h : ∀ i, Module.IsSemiartinian (he.idem i).Corner (he.idem i).Corner) :
    Module.IsSemiartinian A A :=
  isSemiartinian he fun i ↦ have := h i; Module.isSemiartinian_of_isSemiartinian_ring

/-- `A` is left semiartinian iff every corner ring `(he.idem i).Corner` is left semiartinian. -/
theorem isSemiartinian_ring_iff (he : CompleteOrthogonalIdempotents e) :
    Module.IsSemiartinian A A ↔
      ∀ i, Module.IsSemiartinian (he.idem i).Corner (he.idem i).Corner :=
  ⟨fun _ i ↦ IsIdempotentElem.isSemiartinian_corner (he.idem i), fun h ↦ isSemiartinian_ring he h⟩

end CompleteOrthogonalIdempotents

namespace Ring

/-- Năstăsescu–Torrecillas descent of left Dickson splitting: if `A` has left Dickson splitting,
then so does every corner ring `he.Corner`. -/
theorem HasLeftDicksonSplitting.corner {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)
    (hA : HasLeftDicksonSplitting A) : HasLeftDicksonSplitting he.Corner := by
  intro N _ _
  let M := ↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N
  obtain ⟨X, hX⟩ := hA M
  let T : Submodule A M := Module.dicksonTorsion A M
  have hTX : IsCompl (IsIdempotentElem.smulSubmodule he T) (IsIdempotentElem.smulSubmodule he X) :=
    IsIdempotentElem.isCompl_smulSubmodule he hX
  have hSemiT : Module.IsSemiartinian he.Corner (IsIdempotentElem.smulSubmodule he T) := by
    have : Module.IsSemiartinian A T := Module.instIsSemiartinianDicksonTorsion
    have : Module.IsSemiartinian he.Corner ↥(e • (⊤ : Submodule ℤ T)) :=
      IsIdempotentElem.isSemiartinian_smul_top he
    exact Module.IsSemiartinian.of_linearEquiv
      ((LinearEquiv.ofInjective _ (IsIdempotentElem.smulTopLinearMap_injective he
          T.subtype_injective)).trans
        (LinearEquiv.ofEq _ _
          (by rw [IsIdempotentElem.range_smulTopLinearMap he, Submodule.range_subtype])))
  have hSocX : TauCeti.socle he.Corner (IsIdempotentElem.smulSubmodule he X) = ⊥ := by
    rw [TauCeti.socle_eq_bot_iff]; intro S₁ hS₁
    let f := (he.smulTopCoindEquiv N).toLinearMap.comp (IsIdempotentElem.smulSubmodule he X).subtype
    have hf : Function.Injective f :=
      (he.smulTopCoindEquiv N).injective.comp
        (IsIdempotentElem.smulSubmodule he X).subtype_injective
    have hS₀ : IsSimpleModule he.Corner (S₁.map f) :=
      (LinearEquiv.isSimpleModule_iff (S₁.equivMapOfInjective f hf).symm).mpr hS₁
    have hS₀X : S₁.map f ≤ IsIdempotentElem.evalSubmodule he X := fun _ ⟨⟨g, hgX⟩, _, hr⟩ ↦
      ⟨g.1, hgX, by simpa [f] using hr⟩
    obtain ⟨S, hS, hSX⟩ :=
      IsIdempotentElem.exists_isSimpleModule_le_of_isSimpleModule_le_evalSubmodule he hS₀ hS₀X
    have hSbot : S ≤ T ⊓ X :=
      le_inf ((TauCeti.le_socle hS).trans (Module.socle_le_dicksonTorsion A M)) hSX
    rw [hX.inf_eq_bot, le_bot_iff] at hSbot
    exact (S.nontrivial_iff_ne_bot.mp hS.nontrivial) hSbot
  have hSplitM : Module.HasDicksonSplitting he.Corner ↥(e • (⊤ : Submodule ℤ M)) :=
    ⟨IsIdempotentElem.smulSubmodule he X,
      Module.eq_dicksonTorsion_of_isCompl hTX hSemiT hSocX ▸ hTX⟩
  exact hSplitM.of_linearEquiv (he.smulTopCoindEquiv N)

end Ring

/-! ### Section 6: Examples and counterexamples -/

section Examples

private def cornerFstProdRingEquiv {R S : Type*} [Ring R] [Ring S]
    (he : IsIdempotentElem ((1, 0) : R × S)) : he.Corner ≃+* R where
  toFun b := b.1.1
  invFun r := ⟨(r, 0), (r, 0), by simp⟩
  left_inv b := Subtype.ext <| Prod.ext rfl <| by
    simpa only [Prod.snd_mul, mul_zero] using
      congrArg Prod.snd (_root_.IsIdempotentElem.corner_val_mul he b)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem isSemiartinian_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (eqv : R ≃+* S)
    [Module.IsSemiartinian S S] : Module.IsSemiartinian R R := by
  let _ : _root_.Module R S := _root_.Module.compHom S eqv.toRingHom
  have : Module.IsSemiartinian R S :=
    (Module.isSemiartinian_iff_of_surjective eqv.toRingHom eqv.surjective fun _ _ ↦ rfl).mpr
      inferInstance
  exact Module.IsSemiartinian.of_linearEquiv
    ({ eqv with map_smul' := fun r x ↦ map_mul eqv r x } : R ≃ₗ[R] S).symm

namespace IsIdempotentElem

open _root_.IsIdempotentElem

/-- Over `ℚ × ℚ` with `e = (1, 0)`, the coinduced module
`↥(e • ⊤) →ₗ[he.Corner] ↥(e • ⊤)` is nontrivial and has essential socle. -/
theorem isEssential_socle_smulTopLinearMap_ratProd :
    let e : ℚ × ℚ := (1, 0)
    let he : IsIdempotentElem e := Prod.ext (mul_one 1) (mul_zero 0)
    let N := ↥(e • (⊤ : Submodule ℤ (ℚ × ℚ)))
    Nontrivial (N →ₗ[he.Corner] N) ∧
      TauCeti.IsEssential (TauCeti.socle (ℚ × ℚ) (N →ₗ[he.Corner] N)) := by
  intro e he N
  refine ⟨⟨⟨((he.smulTopCoindEquiv N).symm he.smulTopGen).1, 0, fun h0 ↦ ?_⟩⟩, ?_⟩
  · have h1 := LinearMap.congr_fun h0 he.smulTopGen
    rw [smulTopCoindEquiv_symm_apply_coe_apply, smulTopToCorner_smulTopGen, one_smul,
      LinearMap.zero_apply] at h1
    have h2 := congrArg (fun x : N ↦ x.1.1) h1
    norm_num [e] at h2
  · have hntN : Nontrivial N := ⟨⟨he.smulTopGen, 0, fun h0 ↦ by
      have h1 := congrArg (fun x : N ↦ x.1.1) h0; norm_num [e] at h1⟩⟩
    have hSimp : IsSimpleModule he.Corner N := by
      rw [isSimpleModule_iff]
      have : Nontrivial (Submodule he.Corner N) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
      exact ⟨fun U ↦ if hU : U = ⊥ then Or.inl hU else Or.inr <| top_unique fun x _ ↦ by
        obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
        have hu1 : u.1.1 ≠ 0 := fun h0 ↦ hu0 <| Subtype.ext <| Prod.ext h0 <| by
          simpa [e] using (congrArg Prod.snd (he.smul_eq_self_of_mem_smul_top u.2)).symm
        have hx2 : x.1.2 = 0 := by
          simpa [e] using (congrArg Prod.snd (he.smul_eq_self_of_mem_smul_top x.2)).symm
        let b : he.Corner := ⟨(x.1.1 / u.1.1, 0), (x.1.1 / u.1.1, 0), by simp [e]⟩
        have hbx : b • u = x := Subtype.ext <| Prod.ext
          (by change (x.1.1 / u.1.1) * u.1.1 = x.1.1; exact div_mul_cancel₀ _ hu1)
          (by change (0 : ℚ) * u.1.2 = x.1.2; rw [zero_mul, hx2])
        exact hbx ▸ U.smul_mem b huU⟩
    have : TauCeti.IsEssential (TauCeti.socle he.Corner N) := by
      rw [TauCeti.socle_eq_top]; exact TauCeti.isEssential_top
    exact isEssential_socle_smulTopLinearMap he this

/-- `ℚ × ℚ` is left semiartinian via its complete orthogonal idempotents `![(1, 0), (0, 1)]`. -/
theorem isSemiartinian_ratProd : Module.IsSemiartinian (ℚ × ℚ) (ℚ × ℚ) := by
  let e : Fin 2 → ℚ × ℚ := ![(1, 0), (0, 1)]
  have he : CompleteOrthogonalIdempotents e :=
    _root_.CompleteOrthogonalIdempotents.pair_iffₛ.mpr ⟨by ext <;> simp, by ext <;> simp⟩
  refine CompleteOrthogonalIdempotents.isSemiartinian_ring he fun i ↦ ?_
  fin_cases i
  · exact isSemiartinian_of_ringEquiv (cornerFstProdRingEquiv (he.idem 0))
  · exact isSemiartinian_of_ringEquiv
      ({ toFun := fun b ↦ b.1.2
         invFun := fun r ↦ ⟨(0, r), (0, r), by simp [e]⟩
         left_inv := fun b ↦ Subtype.ext <| Prod.ext (by
           simpa only [e, Matrix.cons_val_one, Matrix.cons_val_zero, Prod.fst_mul, mul_zero]
             using congrArg Prod.fst ((he.idem 1).corner_val_mul b)) rfl
         right_inv := fun _ ↦ rfl
         map_mul' := fun _ _ ↦ rfl
         map_add' := fun _ _ ↦ rfl } : (he.idem 1).Corner ≃+* ℚ)

/-- For `e = (1, 0) : ℤ × ℤ`, the corner ring `he.Corner` is not left semiartinian. -/
theorem not_isSemiartinian_corner_fst_intProd :
    let he : IsIdempotentElem ((1, 0) : ℤ × ℤ) := Prod.ext (mul_one 1) (mul_zero 0)
    ¬ Module.IsSemiartinian he.Corner he.Corner := by
  intro he _; exact Module.not_isSemiartinian_int
    (isSemiartinian_of_ringEquiv (cornerFstProdRingEquiv he).symm)

/-- `ℤ × ℤ` is not left semiartinian. -/
theorem not_isSemiartinian_intProd : ¬ Module.IsSemiartinian (ℤ × ℤ) (ℤ × ℤ) := fun _ ↦
  not_isSemiartinian_corner_fst_intProd
    (isSemiartinian_corner
      (Prod.ext (mul_one (1 : ℤ)) (mul_zero (0 : ℤ)) : IsIdempotentElem ((1, 0) : ℤ × ℤ)))

end IsIdempotentElem

namespace Ring

/-- The corner ring of `(1, 0) : ℚ × ℚ` has left Dickson splitting. -/
theorem hasLeftDicksonSplitting_corner_fst_ratProd :
    let he : IsIdempotentElem ((1, 0) : ℚ × ℚ) := Prod.ext (mul_one 1) (mul_zero 0)
    HasLeftDicksonSplitting he.Corner := by
  intro he; exact (hasLeftDicksonSplitting_iff_of_ringEquiv (cornerFstProdRingEquiv he)).mpr
    hasLeftDicksonSplitting_rat

/-- The corner ring of `(1, 0) : ℤ × ℤ` does not have left Dickson splitting. -/
theorem not_hasLeftDicksonSplitting_corner_fst_intProd :
    let he : IsIdempotentElem ((1, 0) : ℤ × ℤ) := Prod.ext (mul_one 1) (mul_zero 0)
    ¬ HasLeftDicksonSplitting he.Corner := by
  intro he h; exact not_hasLeftDicksonSplitting_int
    ((hasLeftDicksonSplitting_iff_of_ringEquiv (cornerFstProdRingEquiv he)).mp h)

end Ring

end Examples

end PaperLib
