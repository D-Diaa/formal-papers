module

public import PaperLib.AlgebraicGeometry.Prismatization.CartierWittDivisor
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.NNRat.Defs

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.NNRat.Lemmas

/-!
# Admissible `W(R)`-Modules and Filtered Cartier–Witt Divisors

The fundamental Frobenius exact sequence `0 → W[F] → W → F_* W → 0` on `p`-typical Witt
vectors whenever Witt Frobenius is surjective (for instance, over any semiperfect ring of
characteristic `p`), the `F`-kernel zeroth-coordinate reduction `W(R)[F] → R` and ideal
`frobeniusKerCoeffZeroIdeal`, admissible `W(R)`-modules and their rigid morphisms, pushout and
pullback admissible modules, filtered Cartier–Witt divisors parameterizing the Nygaard-filtered
prismatization `ℤ_p^𝒩(R)` with Frobenius and Rees-zero-coordinate compatibility, canonical maps
(`i_Hod`, `i_{dR,+}`, and the true pullback open immersion `j_{dR}` on principal Cartier–Witt
divisors together with its comparison isomorphism at `ξ = p`), the cone quotient isomorphism
`W(R) ⧸ im(g, V) ≃+* R ⧸ (g_0)`, and the truncated semiperfect ring
`SemiperfectTruncated p = 𝔽_p[t^{ℚ≥0}] ⧸ (t^{≥1})`.

## Main declarations

- `WittVector.frobeniusKer`, `WittVector.frobeniusKerCoeffZero`,
  `WittVector.frobeniusKerCoeffZeroIdeal`, `WittVector.FrobeniusPushforward`,
  `WittVector.frobeniusLinearMap`, `WittVector.verschiebungLinearMap`
- `WittVector.frobenius_surjective_of_surjective_frobenius`,
  `WittVector.frobenius_surjective_of_perfect`, `WittVector.ker_frobeniusLinearMap`,
  `WittVector.frobeniusLinearMap_surjective`, `WittVector.frobeniusLinearMap_verschiebungLinearMap`,
  `WittVector.verschiebungLinearMap_frobeniusLinearMap`,
  `WittVector.range_verschiebungLinearMap_eq_ker_constantCoeff`,
  `WittVector.quotientRangeVerschiebungEquiv`
- `AlgebraicGeometry.AdmissibleWittModule`, `AlgebraicGeometry.AdmissibleWittModule.split`,
  `AlgebraicGeometry.AdmissibleWittModule.ofWitt`,
  `AlgebraicGeometry.AdmissibleWittModule.pullbackPrincipal`,
  `AlgebraicGeometry.AdmissibleWittModule.pushoutRel`,
  `AlgebraicGeometry.AdmissibleWittModule.pushout`,
  `AlgebraicGeometry.AdmissibleWittModule.pushoutVOneMap`,
  `AlgebraicGeometry.AdmissibleWittModule.frobenius_pushoutVOneMap`,
  `AlgebraicGeometry.AdmissibleWittModule.pushoutEquivWittOfBijective`,
  `AlgebraicGeometry.AdmissibleWittModule.pushoutVOneMap_eq_mul_pushoutEquivWittOfBijective`,
  `AlgebraicGeometry.AdmissibleWittModule.pushoutEquivSplitOfZero`,
  `AlgebraicGeometry.AdmissibleWittModule.pushoutVOneMap_zero_eq_verschiebung`,
  `AlgebraicGeometry.AdmissibleWittModule.Hom`,
  `AlgebraicGeometry.AdmissibleWittModule.Hom.ext_toLinearMap`
- `AlgebraicGeometry.FilteredCartierWittDivisor`,
  `AlgebraicGeometry.FilteredCartierWittDivisor.map_incl_mem_frobeniusKer`,
  `AlgebraicGeometry.FilteredCartierWittDivisor.hodgeRees`,
  `AlgebraicGeometry.FilteredCartierWittDivisor.deRhamReesPrincipal`,
  `AlgebraicGeometry.FilteredCartierWittDivisor.ofPrincipalCartierWitt`,
  `AlgebraicGeometry.FilteredCartierWittDivisor.ofPrincipalCartierWittQuotientEquiv`,
  `AlgebraicGeometry.FilteredCartierWittDivisor.deRhamReesPrincipalOneEquivPullbackPrincipal`,
  `AlgebraicGeometry.FilteredCartierWittDivisor.pushoutVOne`,
  `AlgebraicGeometry.FilteredCartierWittDivisor.IsUnitRees`,
  `AlgebraicGeometry.FilteredCartierWittDivisor.IsZeroRees`
- `AlgebraicGeometry.coneQuotientEquiv`
- `AlgebraicGeometry.semiperfectTruncatedIdeal`, `AlgebraicGeometry.SemiperfectTruncated`,
  `AlgebraicGeometry.SemiperfectTruncated.frobenius_surjective`,
  `AlgebraicGeometry.SemiperfectTruncated.wittFrobenius_surjective`,
  `AlgebraicGeometry.SemiperfectTruncated.teichmullerRoot`,
  `AlgebraicGeometry.SemiperfectTruncated.frobeniusKerCoeffZeroIdeal_ne_top`,
  `AlgebraicGeometry.exists_semiperfect_admissible_and_pushout_witness`
-/

@[expose] public section

universe u

namespace WittVector

section FrobeniusExact

variable (p : ℕ) [hp : Fact p.Prime] (R : Type u) [CommRing R]

local notation "𝕎" => WittVector p

/-- The kernel ideal `W(R)[F] := ker (WittVector.frobenius : 𝕎 R →+* 𝕎 R)`. -/
noncomputable def frobeniusKer : Ideal (WittVector p R) :=
  RingHom.ker (frobenius (p := p) (R := R))

/-- Definitional unfolding of `WittVector.frobeniusKer`. -/
theorem frobeniusKer_def :
    frobeniusKer p R = RingHom.ker (frobenius (p := p) (R := R)) := rfl

variable {p R} in
/-- Membership in `WittVector.frobeniusKer p R` means `WittVector.frobenius x = 0`. -/
@[simp, grind =] theorem mem_frobeniusKer_iff {x : WittVector p R} :
    x ∈ frobeniusKer p R ↔ frobenius x = 0 := Iff.rfl

/-- Canonical `constantCoeff`-semilinear reduction `W(R)[F] → R`, sending `y ↦ y.1.coeff 0`. -/
noncomputable def frobeniusKerCoeffZero :
    frobeniusKer p R →ₛₗ[constantCoeff (p := p) (R := R)] R where
  toFun y := y.1.coeff 0
  map_add' y₁ y₂ := add_coeff_zero y₁.1 y₂.1
  map_smul' w y := mul_coeff_zero w y.1

@[simp, grind =] theorem frobeniusKerCoeffZero_apply (y : frobeniusKer p R) :
    frobeniusKerCoeffZero p R y = y.1.coeff 0 := rfl

/-- The ideal in `R` generated by the zeroth Witt coordinates `{y.1.coeff 0 | y ∈ W(R)[F]}`
(the `H^0` relation ideal of the divided-power hull `R^♯`). -/
def frobeniusKerCoeffZeroIdeal : Ideal R :=
  Ideal.span (Set.range fun y : frobeniusKer p R ↦ y.1.coeff 0)

/-- Definitional unfolding of `WittVector.frobeniusKerCoeffZeroIdeal`. -/
theorem frobeniusKerCoeffZeroIdeal_def :
    frobeniusKerCoeffZeroIdeal p R =
      Ideal.span (Set.range fun y : frobeniusKer p R ↦ y.1.coeff 0) := rfl

variable {p R} in
/-- Because `W(R)[F]` is a `W(R)`-ideal and `teichmuller p` splits `constantCoeff`, membership in
`frobeniusKerCoeffZeroIdeal p R` is equivalent to being `y.1.coeff 0` for some `y ∈ W(R)[F]`. -/
theorem mem_frobeniusKerCoeffZeroIdeal_iff {r : R} :
    r ∈ frobeniusKerCoeffZeroIdeal p R ↔ ∃ y : frobeniusKer p R, y.1.coeff 0 = r := by
  refine ⟨fun hr ↦ ?_, fun ⟨y, hy⟩ ↦ Ideal.subset_span ⟨y, hy⟩⟩
  refine Submodule.span_induction (p := fun x _ ↦ ∃ y : frobeniusKer p R, y.1.coeff 0 = x)
    (by rintro _ ⟨y, rfl⟩; exact ⟨y, rfl⟩) ⟨0, by simp⟩
    (by rintro _ _ _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, add_coeff_zero y₁.1 y₂.1⟩)
    (by rintro c _ _ ⟨y, rfl⟩; refine ⟨teichmuller p c • y, ?_⟩
        change (teichmuller p c * y.1).coeff 0 = c * y.1.coeff 0
        rw [mul_coeff_zero, teichmuller_coeff_zero]) hr

/-- Over a perfect ring of characteristic `p`, `W(R)[F] = 0`, so `frobeniusKerCoeffZeroIdeal = ⊥`.
-/
@[simp] theorem frobeniusKerCoeffZeroIdeal_eq_bot_of_perfect [CharP R p] [PerfectRing R p] :
    frobeniusKerCoeffZeroIdeal p R = ⊥ := by
  rw [eq_bot_iff]; intro r hr
  obtain ⟨y, rfl⟩ := mem_frobeniusKerCoeffZeroIdeal_iff.mp hr
  have hy0 : y.1 = 0 := (frobenius_bijective p R).injective <| by
    rw [mem_frobeniusKer_iff.mp y.2, map_zero]
  rw [hy0, zero_coeff, Submodule.mem_bot]

/-- Naturality of `frobeniusKerCoeffZeroIdeal` along any ring homomorphism `f : R →+* S`:
`frobeniusKerCoeffZeroIdeal p R` maps into `frobeniusKerCoeffZeroIdeal p S`. -/
theorem map_frobeniusKerCoeffZeroIdeal_le {S : Type u} [CommRing S] (f : R →+* S) :
    (frobeniusKerCoeffZeroIdeal p R).map f ≤ frobeniusKerCoeffZeroIdeal p S := by
  rw [Ideal.map_le_iff_le_comap]; intro r hr
  obtain ⟨y, rfl⟩ := mem_frobeniusKerCoeffZeroIdeal_iff.mp hr
  refine mem_frobeniusKerCoeffZeroIdeal_iff.mpr ⟨⟨WittVector.map f y.1, ?_⟩, map_coeff f y.1 0⟩
  rw [mem_frobeniusKer_iff, ← (WittVector.frobenius_isPoly p).map f y.1,
    mem_frobeniusKer_iff.mp y.2, map_zero]

/-- Wrapper type carrying the Frobenius pushforward `F_* M` of a `WittVector p R`-module `M`,
where `w : WittVector p R` acts by `w • ⟨m⟩ := ⟨WittVector.frobenius w • m⟩`. -/
@[ext] structure FrobeniusPushforward (M : Type u) [AddCommGroup M]
    [Module (WittVector p R) M] where
  /-- The underlying element of `M`. -/
  val : M

namespace FrobeniusPushforward
variable {p R} {M : Type u} [AddCommGroup M] [Module (WittVector p R) M]

instance instZero : Zero (FrobeniusPushforward p R M) := ⟨⟨0⟩⟩
instance instAdd : Add (FrobeniusPushforward p R M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (FrobeniusPushforward p R M) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (FrobeniusPushforward p R M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instNSMul : SMul ℕ (FrobeniusPushforward p R M) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instZSMul : SMul ℤ (FrobeniusPushforward p R M) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance instAddCommGroup : AddCommGroup (FrobeniusPushforward p R M) where
  add_assoc a b c := FrobeniusPushforward.ext (add_assoc a.val b.val c.val)
  zero_add a := FrobeniusPushforward.ext (zero_add a.val)
  add_zero a := FrobeniusPushforward.ext (add_zero a.val)
  nsmul := (· • ·)
  nsmul_zero a := FrobeniusPushforward.ext (zero_nsmul a.val)
  nsmul_succ n a := FrobeniusPushforward.ext (succ_nsmul a.val n)
  zsmul := (· • ·)
  zsmul_zero' a := FrobeniusPushforward.ext (zero_zsmul a.val)
  zsmul_succ' n a := FrobeniusPushforward.ext (by
    change ((n.succ : ℕ) : ℤ) • a.val = ((n : ℕ) : ℤ) • a.val + a.val
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n a := FrobeniusPushforward.ext (by
    change Int.negSucc n • a.val = -(((n.succ : ℕ) : ℤ) • a.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel a := FrobeniusPushforward.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := FrobeniusPushforward.ext (sub_eq_add_neg a.val b.val)
  add_comm a b := FrobeniusPushforward.ext (add_comm a.val b.val)

noncomputable instance instSMul : SMul (WittVector p R) (FrobeniusPushforward p R M) :=
  ⟨fun w x ↦ ⟨frobenius w • x.val⟩⟩

noncomputable instance instModule : Module (WittVector p R) (FrobeniusPushforward p R M) where
  one_smul x := FrobeniusPushforward.ext (by change frobenius (1 : 𝕎 R) • x.val = x.val; simp)
  mul_smul w₁ w₂ x := FrobeniusPushforward.ext (by
    change frobenius (w₁ * w₂) • x.val = frobenius w₁ • (frobenius w₂ • x.val)
    rw [map_mul, mul_smul])
  smul_zero w := FrobeniusPushforward.ext (by change frobenius w • (0 : M) = 0; simp)
  smul_add w x y := FrobeniusPushforward.ext (smul_add (frobenius w) x.val y.val)
  add_smul w₁ w₂ x := FrobeniusPushforward.ext (by
    change frobenius (w₁ + w₂) • x.val = frobenius w₁ • x.val + frobenius w₂ • x.val
    rw [map_add, add_smul])
  zero_smul x := FrobeniusPushforward.ext (by change frobenius (0 : 𝕎 R) • x.val = 0; simp)

@[simp, grind =] theorem val_zero : (0 : FrobeniusPushforward p R M).val = 0 := rfl
@[simp, grind =] theorem val_add (x y : FrobeniusPushforward p R M) :
    (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg (x : FrobeniusPushforward p R M) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : FrobeniusPushforward p R M) :
    (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_smul (w : WittVector p R) (x : FrobeniusPushforward p R M) :
    (w • x).val = frobenius w • x.val := rfl

/-- Push forward a `WittVector p R`-linear map `f : M →ₗ[𝕎 R] N` to `F_* M →ₗ[𝕎 R] F_* N`. -/
noncomputable def map {N : Type u} [AddCommGroup N] [Module (WittVector p R) N]
    (f : M →ₗ[WittVector p R] N) :
    FrobeniusPushforward p R M →ₗ[WittVector p R] FrobeniusPushforward p R N where
  toFun x := ⟨f x.val⟩
  map_add' x y := FrobeniusPushforward.ext (map_add f x.val y.val)
  map_smul' w x := FrobeniusPushforward.ext (map_smul f (frobenius w) x.val)
@[simp, grind =] theorem map_val {N : Type u} [AddCommGroup N] [Module (WittVector p R) N]
    (f : M →ₗ[WittVector p R] N) (x : FrobeniusPushforward p R M) : (map f x).val = f x.val := rfl
end FrobeniusPushforward

/-- Witt-vector Frobenius as a `WittVector p R`-linear map `W(R) →ₗ[W(R)] F_* W(R)`. -/
noncomputable def frobeniusLinearMap :
    WittVector p R →ₗ[WittVector p R] FrobeniusPushforward p R (WittVector p R) where
  toFun x := ⟨frobenius x⟩
  map_add' x y := FrobeniusPushforward.ext (map_add frobenius x y)
  map_smul' w x := FrobeniusPushforward.ext (map_mul frobenius w x)
@[simp, grind =] theorem frobeniusLinearMap_val (x : WittVector p R) :
    (frobeniusLinearMap p R x).val = frobenius x := rfl

/-- Witt-vector Verschiebung as a `WittVector p R`-linear map `F_* W(R) →ₗ[W(R)] W(R)`. -/
noncomputable def verschiebungLinearMap :
    FrobeniusPushforward p R (WittVector p R) →ₗ[WittVector p R] WittVector p R where
  toFun x := verschiebung x.val
  map_add' x y := map_add verschiebung x.val y.val
  map_smul' w x := by
    change verschiebung (frobenius w * x.val) = w * verschiebung x.val
    rw [mul_comm (frobenius w) x.val, verschiebung_mul_frobenius, mul_comm]
@[simp, grind =] theorem verschiebungLinearMap_apply
    (x : FrobeniusPushforward p R (WittVector p R)) :
    verschiebungLinearMap p R x = verschiebung x.val := rfl

theorem frobeniusKer_subtype_injective : Function.Injective (frobeniusKer p R).subtype :=
  Subtype.val_injective
@[simp, grind =] theorem ker_frobeniusLinearMap :
    LinearMap.ker (frobeniusLinearMap p R) = frobeniusKer p R := by
  ext x; simp [LinearMap.mem_ker, FrobeniusPushforward.ext_iff]
theorem range_frobeniusKer_subtype_eq_ker_frobeniusLinearMap :
    LinearMap.range (frobeniusKer p R).subtype = LinearMap.ker (frobeniusLinearMap p R) := by
  rw [Submodule.range_subtype, ker_frobeniusLinearMap]

/-- Over a char-`p` ring `R` with surjective Frobenius, Witt Frobenius is surjective. -/
theorem frobenius_surjective_of_surjective_frobenius [CharP R p]
    (hR : Function.Surjective (_root_.frobenius R p)) :
    Function.Surjective (frobenius (p := p) (R := R)) := fun y ↦ by
  choose g hg using fun n ↦ hR (y.coeff n)
  exact ⟨mk p g, by ext n; rw [coeff_frobenius_charP, coeff_mk]; exact hg n⟩
theorem frobenius_surjective_of_perfect [CharP R p] [PerfectRing R p] :
    Function.Surjective (frobenius (p := p) (R := R)) := (frobenius_bijective p R).surjective
theorem frobeniusLinearMap_surjective (hF : Function.Surjective (frobenius (p := p) (R := R))) :
    Function.Surjective (frobeniusLinearMap p R) := fun y ↦ by
  obtain ⟨x, hx⟩ := hF y.val; exact ⟨x, FrobeniusPushforward.ext hx⟩

@[grind =] theorem frobeniusLinearMap_verschiebungLinearMap
    (x : FrobeniusPushforward p R (WittVector p R)) :
    frobeniusLinearMap p R (verschiebungLinearMap p R x) = (p : WittVector p R) • x :=
  FrobeniusPushforward.ext (by
    change frobenius (verschiebung x.val) = frobenius (p : WittVector p R) * x.val
    rw [frobenius_verschiebung, map_natCast, mul_comm])
@[grind =] theorem verschiebungLinearMap_frobeniusLinearMap [CharP R p] (x : WittVector p R) :
    verschiebungLinearMap p R (frobeniusLinearMap p R x) = (p : WittVector p R) * x := by
  simpa [verschiebungLinearMap, frobeniusLinearMap, mul_comm] using verschiebung_frobenius x

@[simp, grind =] theorem range_verschiebungLinearMap_eq_ker_constantCoeff :
    LinearMap.range (verschiebungLinearMap p R) =
      RingHom.ker (constantCoeff (p := p) (R := R)) := by
  ext w; refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ verschiebung_coeff_zero x.val, fun hw ↦ ?_⟩
  refine ⟨⟨mk p fun n ↦ w.coeff (n + 1)⟩, ?_⟩
  ext (_ | n)
  · exact (verschiebung_coeff_zero _).trans hw.symm
  · simp

/-- Canonical ring isomorphism `W(R) ⧸ range(V) ≃+* R` over any commutative ring `R`. -/
noncomputable def quotientRangeVerschiebungEquiv :
    (WittVector p R ⧸ LinearMap.range (verschiebungLinearMap p R)) ≃+* R :=
  (Ideal.quotEquivOfEq (range_verschiebungLinearMap_eq_ker_constantCoeff p R)).trans
    (RingHom.quotientKerEquivOfSurjective (constantCoeff_surjective p))
theorem quotientRangeVerschiebungEquiv_def :
    quotientRangeVerschiebungEquiv p R =
      (Ideal.quotEquivOfEq (range_verschiebungLinearMap_eq_ker_constantCoeff p R)).trans
        (RingHom.quotientKerEquivOfSurjective (constantCoeff_surjective p)) := rfl
@[simp, grind =] theorem quotientRangeVerschiebungEquiv_mk (w : WittVector p R) :
    quotientRangeVerschiebungEquiv p R
      (Ideal.Quotient.mk (LinearMap.range (verschiebungLinearMap p R)) w) = w.coeff 0 := rfl
@[simp, grind =] theorem quotientRangeVerschiebungEquiv_symm_apply (r : R) :
    (quotientRangeVerschiebungEquiv p R).symm r =
      Ideal.Quotient.mk (LinearMap.range (verschiebungLinearMap p R)) (teichmuller p r) :=
  (quotientRangeVerschiebungEquiv p R).injective <| by
    rw [RingEquiv.apply_symm_apply, quotientRangeVerschiebungEquiv_mk, teichmuller_coeff_zero]
end FrobeniusExact
end WittVector

namespace AlgebraicGeometry

section AdmissibleModules

/-- An **admissible `W(R)`-module** consists of a `W(R)`-module `carrier` presented by a short
exact sequence `0 → sharpSub → carrier → F_* frobQuot → 0`, where `frobQuot` is an
invertible `W(R)`-module, together with an associated invertible `R`-module `sharpLine`. -/
structure AdmissibleWittModule (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] where
  /-- The underlying `WittVector p R`-module `M`. -/
  carrier : Type u
  /-- Additive commutative group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- `WittVector p R`-module structure on `carrier`. -/
  [module : Module (WittVector p R) carrier]
  /-- The associated invertible `R`-module `L`. -/
  sharpLine : Type u
  /-- Additive commutative group structure on `sharpLine`. -/
  [sharpLineAddCommGroup : AddCommGroup sharpLine]
  /-- `R`-module structure on `sharpLine`. -/
  [sharpLineModule : Module R sharpLine]
  /-- Invertibility of `sharpLine` over `R`. -/
  [sharpLineInvertible : Module.Invertible R sharpLine]
  /-- The submodule term `M♯` in the admissible short exact sequence. -/
  sharpSub : Type u
  /-- Additive commutative group structure on `sharpSub`. -/
  [sharpSubAddCommGroup : AddCommGroup sharpSub]
  /-- `WittVector p R`-module structure on `sharpSub`. -/
  [sharpSubModule : Module (WittVector p R) sharpSub]
  /-- The invertible `WittVector p R`-module `M'` whose Frobenius pushforward is the quotient. -/
  frobQuot : Type u
  /-- Additive commutative group structure on `frobQuot`. -/
  [frobQuotAddCommGroup : AddCommGroup frobQuot]
  /-- `WittVector p R`-module structure on `frobQuot`. -/
  [frobQuotModule : Module (WittVector p R) frobQuot]
  /-- Invertibility of `frobQuot` over `WittVector p R`. -/
  [frobQuotInvertible : Module.Invertible (WittVector p R) frobQuot]
  /-- Injective `WittVector p R`-linear inclusion `M♯ → M`. -/
  incl : sharpSub →ₗ[WittVector p R] carrier
  /-- Surjective `WittVector p R`-linear projection `M → F_* M'`. -/
  proj : carrier →ₗ[WittVector p R] WittVector.FrobeniusPushforward p R frobQuot
  /-- Semilinear zeroth-coordinate reduction `M♯ → L` along `WittVector.constantCoeff`. -/
  sharpCoeffZero : sharpSub →ₛₗ[WittVector.constantCoeff (p := p) (R := R)] sharpLine
  /-- Injectivity of `incl`. -/
  incl_injective : Function.Injective incl
  /-- Surjectivity of `proj`. -/
  proj_surjective : Function.Surjective proj
  /-- Exactness `range incl = ker proj`. -/
  exact_seq : LinearMap.range incl = LinearMap.ker proj

attribute [instance]
  AdmissibleWittModule.addCommGroup AdmissibleWittModule.module
  AdmissibleWittModule.sharpLineAddCommGroup AdmissibleWittModule.sharpLineModule
  AdmissibleWittModule.sharpLineInvertible
  AdmissibleWittModule.sharpSubAddCommGroup AdmissibleWittModule.sharpSubModule
  AdmissibleWittModule.frobQuotAddCommGroup AdmissibleWittModule.frobQuotModule
  AdmissibleWittModule.frobQuotInvertible

namespace AdmissibleWittModule

variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R]

/-- Composition `proj ∘ incl = 0` for any admissible `W(R)`-module. -/
@[simp, grind =] theorem proj_incl (M : AdmissibleWittModule p R) (y : M.sharpSub) :
    M.proj (M.incl y) = 0 := by
  have hmem : M.incl y ∈ LinearMap.ker M.proj := M.exact_seq ▸ ⟨y, rfl⟩
  exact hmem

/-- An element of `M.carrier` lies in `ker M.proj` if and only if it is in the image of `M.incl`.
-/
theorem mem_ker_proj_iff (M : AdmissibleWittModule p R) (x : M.carrier) :
    M.proj x = 0 ↔ ∃ y : M.sharpSub, M.incl y = x := by
  change x ∈ LinearMap.ker M.proj ↔ x ∈ LinearMap.range M.incl
  rw [M.exact_seq]

section Split

variable (S : Type u) [AddCommGroup S] [Module (WittVector p R) S]
  (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
  (M' : Type u) [AddCommGroup M'] [Module (WittVector p R) M']
  [Module.Invertible (WittVector p R) M']

/-- Split admissible `W(R)`-module `S × F_* M'` built from any `W(R)`-module `S`, an invertible
`R`-module `L`, an invertible `W(R)`-module `M'`, and an optional semilinear reduction `S → L`. -/
noncomputable def split
    (sharpCoeffZero : S →ₛₗ[WittVector.constantCoeff (p := p) (R := R)] L := 0) :
    AdmissibleWittModule p R where
  carrier := S × WittVector.FrobeniusPushforward p R M'
  sharpLine := L
  sharpSub := S
  frobQuot := M'
  incl := LinearMap.inl (WittVector p R) S (WittVector.FrobeniusPushforward p R M')
  proj := LinearMap.snd (WittVector p R) S (WittVector.FrobeniusPushforward p R M')
  sharpCoeffZero := sharpCoeffZero
  incl_injective := fun _ _ h ↦ congrArg Prod.fst h
  proj_surjective := fun y ↦ ⟨(0, y), rfl⟩
  exact_seq := by
    ext ⟨s, y⟩
    simp only [LinearMap.mem_range, LinearMap.inl_apply, Prod.mk.injEq, exists_eq_left',
      LinearMap.mem_ker, LinearMap.snd_apply, eq_comm]

/-- Definitional unfolding of the carrier of `AdmissibleWittModule.split`. -/
theorem split_carrier
    (sharpCoeffZero : S →ₛₗ[WittVector.constantCoeff (p := p) (R := R)] L := 0) :
    (split (p := p) (R := R) S L M' sharpCoeffZero).carrier =
      (S × WittVector.FrobeniusPushforward p R M') := rfl

@[simp, grind =] theorem split_incl_apply
    (sharpCoeffZero : S →ₛₗ[WittVector.constantCoeff (p := p) (R := R)] L := 0) (s : S) :
    (split (p := p) (R := R) S L M' sharpCoeffZero).incl s = (s, 0) := rfl

@[simp, grind =] theorem split_proj_apply
    (sharpCoeffZero : S →ₛₗ[WittVector.constantCoeff (p := p) (R := R)] L := 0) (s : S)
    (y : WittVector.FrobeniusPushforward p R M') :
    (split (p := p) (R := R) S L M' sharpCoeffZero).proj (s, y) = y := rfl

end Split

variable (p R) in
/-- The fundamental admissible `W(R)`-module `0 → W(R)[F] → W(R) → F_* W(R) → 0` whenever
`WittVector.frobenius` is surjective on `W(R)` (for example, over any semiperfect ring of
characteristic `p`). -/
noncomputable def ofWitt (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R))) :
    AdmissibleWittModule p R where
  carrier := WittVector p R
  sharpLine := R
  sharpSub := WittVector.frobeniusKer p R
  frobQuot := WittVector p R
  incl := (WittVector.frobeniusKer p R).subtype
  proj := WittVector.frobeniusLinearMap p R
  sharpCoeffZero := WittVector.frobeniusKerCoeffZero p R
  incl_injective := WittVector.frobeniusKer_subtype_injective p R
  proj_surjective := WittVector.frobeniusLinearMap_surjective p R hF
  exact_seq := WittVector.range_frobeniusKer_subtype_eq_ker_frobeniusLinearMap p R

/-- Definitional unfolding of `(ofWitt p R hF).incl`. -/
theorem ofWitt_incl_def (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R))) :
    (ofWitt p R hF).incl = (WittVector.frobeniusKer p R).subtype := rfl
@[simp, grind =] theorem ofWitt_incl_apply
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (y : WittVector.frobeniusKer p R) : (ofWitt p R hF).incl y = y.1 := rfl
@[simp, grind =] theorem ofWitt_proj_val
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R))) (x : WittVector p R) :
    ((ofWitt p R hF).proj x).val = WittVector.frobenius x := rfl

section PullbackPrincipal

/-- The pullback `W(R)`-submodule `{(w, x) ∈ W(R) × F_* W(R) | F(w) = ξ * x.val}` realizing the
fiber product `W(R) ×_{F_* W(R)} F_* W(R)` along `F : W(R) → F_* W(R)` and
`F_*(ξ · -) : F_* W(R) → F_* W(R)`. -/
noncomputable def pullbackPrincipalSubmodule (ξ : WittVector p R) :
    Submodule (WittVector p R)
      (WittVector p R × WittVector.FrobeniusPushforward p R (WittVector p R)) :=
  LinearMap.ker
    (((WittVector.frobeniusLinearMap p R).comp
        (LinearMap.fst (WittVector p R) (WittVector p R)
          (WittVector.FrobeniusPushforward p R (WittVector p R)))) -
      ((WittVector.FrobeniusPushforward.map (ξ • LinearMap.id)).comp
        (LinearMap.snd (WittVector p R) (WittVector p R)
          (WittVector.FrobeniusPushforward p R (WittVector p R)))))

@[simp, grind =] theorem mem_pullbackPrincipalSubmodule_iff (ξ : WittVector p R)
    (z : WittVector p R × WittVector.FrobeniusPushforward p R (WittVector p R)) :
    z ∈ pullbackPrincipalSubmodule ξ ↔ WittVector.frobenius z.1 = ξ * z.2.val := by
  change WittVector.frobeniusLinearMap p R z.1 -
      WittVector.FrobeniusPushforward.map (ξ • LinearMap.id) z.2 = 0 ↔ _
  rw [sub_eq_zero, WittVector.FrobeniusPushforward.ext_iff]; rfl

/-- **Pullback admissible `W(R)`-module** `M_ξ = {(w, x) ∈ W(R) × F_* W(R) | F(w) = ξ * x.val}`
attached to a principal element `ξ ∈ W(R)` whenever `WittVector.frobenius` is surjective on `W(R)`,
fitting into `0 → W(R)[F] → M_ξ → F_* W(R) → 0`. -/
noncomputable def pullbackPrincipal
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (ξ : WittVector p R) : AdmissibleWittModule p R where
  carrier := pullbackPrincipalSubmodule ξ
  sharpLine := R
  sharpSub := WittVector.frobeniusKer p R
  frobQuot := WittVector p R
  incl :=
    { toFun := fun y ↦ ⟨(y.1, 0), by
        rw [mem_pullbackPrincipalSubmodule_iff, WittVector.mem_frobeniusKer_iff.mp y.2,
          WittVector.FrobeniusPushforward.val_zero, mul_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero _).symm)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (smul_zero _).symm) }
  proj := (LinearMap.snd (WittVector p R) (WittVector p R)
      (WittVector.FrobeniusPushforward p R (WittVector p R))).comp
    (pullbackPrincipalSubmodule ξ).subtype
  sharpCoeffZero := WittVector.frobeniusKerCoeffZero p R
  incl_injective := fun y₁ y₂ h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)
  proj_surjective := fun x ↦ by
    obtain ⟨w, hw⟩ := hF (ξ * x.val)
    exact ⟨⟨(w, x), (mem_pullbackPrincipalSubmodule_iff ξ (w, x)).mpr hw⟩, rfl⟩
  exact_seq := by
    ext ⟨⟨w, x⟩, hwx⟩
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, hy⟩; exact (congrArg (fun z ↦ z.1.2) hy).symm
    · have hx0 : x = 0 := hx
      have hw : w ∈ WittVector.frobeniusKer p R := by
        rw [WittVector.mem_frobeniusKer_iff, (mem_pullbackPrincipalSubmodule_iff ξ _).mp hwx,
          hx0, WittVector.FrobeniusPushforward.val_zero, mul_zero]
      exact ⟨⟨w, hw⟩, Subtype.ext (Prod.ext rfl hx0.symm)⟩

@[simp, grind =] theorem pullbackPrincipal_incl_val
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (ξ : WittVector p R) (y : WittVector.frobeniusKer p R) :
    ((pullbackPrincipal hF ξ).incl y).1 = (y.1, 0) := rfl

@[simp, grind =] theorem pullbackPrincipal_proj_apply
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (ξ : WittVector p R) (z : (pullbackPrincipal hF ξ).carrier) :
    (pullbackPrincipal hF ξ).proj z = z.1.2 := rfl

end PullbackPrincipal
section Pushout
variable {S : Type u} [AddCommGroup S] [Module (WittVector p R) S]
/-- The pushout relation submodule `{(y, -u♯(y)) | y ∈ W(R)[F]}` in `W(R) × S`. -/
noncomputable def pushoutRel (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) :
    Submodule (WittVector p R) (WittVector p R × S) :=
  LinearMap.range ((WittVector.frobeniusKer p R).subtype.prod (-uSharp))
theorem pushoutRel_def (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) :
    pushoutRel uSharp =
      LinearMap.range ((WittVector.frobeniusKer p R).subtype.prod (-uSharp)) := rfl
@[simp, grind =] theorem mem_pushoutRel_iff
    (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) (x : WittVector p R × S) :
    x ∈ pushoutRel uSharp ↔
      ∃ y : WittVector.frobeniusKer p R, y.1 = x.1 ∧ -uSharp y = x.2 :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y, congrArg Prod.fst hy, congrArg Prod.snd hy⟩,
   fun ⟨y, h1, h2⟩ ↦ ⟨y, Prod.ext h1 h2⟩⟩

/-- Pushout admissible `W(R)`-module `(W(R) × S) ⧸ pushoutRel uSharp` obtained by pushing out
`0 → W(R)[F] → W(R) → F_* W(R) → 0` along `uSharp : W(R)[F] →ₗ[W(R)] S`. -/
noncomputable def pushout (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) : AdmissibleWittModule p R where
  carrier := (WittVector p R × S) ⧸ pushoutRel uSharp
  sharpLine := L
  sharpSub := S
  frobQuot := WittVector p R
  incl := (Submodule.mkQ (pushoutRel uSharp)).comp
    (LinearMap.inr (WittVector p R) (WittVector p R) S)
  proj := Submodule.liftQ (pushoutRel uSharp)
    ((WittVector.frobeniusLinearMap p R).comp (LinearMap.fst (WittVector p R) (WittVector p R) S))
    (by
      rintro ⟨w, s⟩ hmem; rcases (mem_pushoutRel_iff uSharp (w, s)).mp hmem with ⟨y, rfl, -⟩
      exact WittVector.FrobeniusPushforward.ext (WittVector.mem_frobeniusKer_iff.mp y.2))
  sharpCoeffZero := 0
  incl_injective := fun s₁ s₂ h ↦ by
    change Submodule.Quotient.mk ((0 : WittVector p R), s₁) =
      Submodule.Quotient.mk ((0 : WittVector p R), s₂) at h
    rw [Submodule.Quotient.eq] at h
    rcases (mem_pushoutRel_iff uSharp _).mp h with ⟨y, hy0, hys⟩
    have hy : y = 0 := Subtype.ext (by simpa using hy0)
    exact sub_eq_zero.mp (by simpa [hy] using hys.symm)
  proj_surjective := fun v ↦ by
    obtain ⟨w, hw⟩ := WittVector.frobeniusLinearMap_surjective p R hF v
    exact ⟨Submodule.Quotient.mk (w, (0 : S)), hw⟩
  exact_seq := by
    ext x; obtain ⟨⟨w, s⟩, rfl⟩ := Submodule.Quotient.mk_surjective (pushoutRel uSharp) x
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hx ↦ ?_⟩
    · change Submodule.Quotient.mk ((0 : WittVector p R), t) = Submodule.Quotient.mk (w, s) at ht
      rw [← ht]; exact map_zero (WittVector.frobeniusLinearMap p R)
    · let y : WittVector.frobeniusKer p R :=
        ⟨w, WittVector.mem_frobeniusKer_iff.mpr (congrArg WittVector.FrobeniusPushforward.val hx)⟩
      refine ⟨s + uSharp y, ?_⟩
      change Submodule.Quotient.mk ((0 : WittVector p R), s + uSharp y) =
        Submodule.Quotient.mk (w, s)
      rw [eq_comm, Submodule.Quotient.eq]
      exact (mem_pushoutRel_iff uSharp _).mpr ⟨y, by simp [y], by simp⟩

theorem pushout_carrier (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) :
    (pushout hF L uSharp).carrier = ((WittVector p R × S) ⧸ pushoutRel uSharp) := rfl
@[simp, grind =] theorem pushout_incl_apply
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) (s : S) :
    (pushout hF L uSharp).incl s = Submodule.Quotient.mk ((0 : WittVector p R), s) := rfl
@[simp, grind =] theorem pushout_proj_mk
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) (w : WittVector p R) (s : S) :
    (pushout hF L uSharp).proj (Submodule.Quotient.mk (w, s)) =
      WittVector.frobeniusLinearMap p R w := rfl

/-- The canonical `W(R)`-linear map `[(w, s)] ↦ V(1) * w` on `pushout hF L uSharp`. -/
noncomputable def pushoutVOneMap (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) :
    (pushout hF L uSharp).carrier →ₗ[WittVector p R] WittVector p R :=
  Submodule.liftQ (pushoutRel uSharp)
    ((WittVector.verschiebung (1 : WittVector p R) • LinearMap.id).comp
      (LinearMap.fst (WittVector p R) (WittVector p R) S))
    (by
      rintro ⟨w, s⟩ hmem; rcases (mem_pushoutRel_iff uSharp (w, s)).mp hmem with ⟨y, rfl, -⟩
      change WittVector.verschiebung (1 : WittVector p R) * y.1 = 0
      rw [← WittVector.verschiebung_mul_frobenius, WittVector.mem_frobeniusKer_iff.mp y.2,
        mul_zero, map_zero])
@[simp, grind =] theorem pushoutVOneMap_mk
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) (w : WittVector p R) (s : S) :
    pushoutVOneMap hF L uSharp (Submodule.Quotient.mk (w, s)) =
      WittVector.verschiebung (1 : WittVector p R) * w := rfl
theorem frobenius_pushoutVOneMap (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S)
    (x : (pushout hF L uSharp).carrier) :
    WittVector.frobenius (pushoutVOneMap hF L uSharp x) =
      (p : WittVector p R) • ((pushout hF L uSharp).proj x).val := by
  obtain ⟨⟨w, s⟩, rfl⟩ := Submodule.Quotient.mk_surjective (pushoutRel uSharp) x
  change WittVector.frobenius (WittVector.verschiebung (1 : WittVector p R) * w) =
    (p : WittVector p R) * WittVector.frobenius w
  rw [map_mul, WittVector.frobenius_verschiebung, one_mul]

/-- When `uSharp` is bijective, `(pushout hF L uSharp).carrier ≃ₗ[W(R)] W(R)` via
`[(w, s)] ↦ w + (uSharp⁻¹ s).1`. -/
noncomputable def pushoutEquivWittOfBijective
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    {uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S} (hu : Function.Bijective uSharp) :
    (pushout hF L uSharp).carrier ≃ₗ[WittVector p R] WittVector p R :=
  let e : WittVector.frobeniusKer p R ≃ₗ[WittVector p R] S := LinearEquiv.ofBijective uSharp hu
  LinearEquiv.ofLinearMap
    (Submodule.liftQ (pushoutRel uSharp)
      ((LinearMap.fst (WittVector p R) (WittVector p R) S) +
        ((WittVector.frobeniusKer p R).subtype.comp
          (e.symm.toLinearMap.comp (LinearMap.snd (WittVector p R) (WittVector p R) S))))
      (by
        rintro ⟨w, s⟩ hmem; rcases (mem_pushoutRel_iff uSharp (w, s)).mp hmem with ⟨y, rfl, rfl⟩
        change y.1 + (e.symm (-e y)).1 = 0
        rw [map_neg, e.symm_apply_apply, Submodule.coe_neg, add_neg_cancel]))
    ((Submodule.mkQ (pushoutRel uSharp)).comp (LinearMap.inl (WittVector p R) (WittVector p R) S))
    (LinearMap.ext fun w ↦ by change w + (e.symm 0).1 = w; simp)
    (LinearMap.ext fun x ↦ by
      obtain ⟨⟨w, s⟩, rfl⟩ := Submodule.Quotient.mk_surjective (pushoutRel uSharp) x
      change Submodule.Quotient.mk (w + (e.symm s).1, (0 : S)) = Submodule.Quotient.mk (w, s)
      rw [Submodule.Quotient.eq]
      exact (mem_pushoutRel_iff uSharp _).mpr ⟨e.symm s, by simp, by simp [e]⟩)

@[simp, grind =] theorem pushoutEquivWittOfBijective_mk
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    {uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S} (hu : Function.Bijective uSharp)
    (w : WittVector p R) (s : S) :
    pushoutEquivWittOfBijective hF L hu (Submodule.Quotient.mk (w, s)) =
      w + ((LinearEquiv.ofBijective uSharp hu).symm s).1 := rfl
@[simp, grind =] theorem pushoutEquivWittOfBijective_symm_apply
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    {uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S} (hu : Function.Bijective uSharp)
    (w : WittVector p R) :
    (pushoutEquivWittOfBijective hF L hu).symm w = Submodule.Quotient.mk (w, (0 : S)) := rfl

theorem pushoutVOneMap_eq_mul_pushoutEquivWittOfBijective
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    {uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S} (hu : Function.Bijective uSharp)
    (x : (pushout hF L uSharp).carrier) :
    pushoutVOneMap hF L uSharp x =
      WittVector.verschiebung (1 : WittVector p R) * pushoutEquivWittOfBijective hF L hu x := by
  obtain ⟨⟨w, s⟩, rfl⟩ := Submodule.Quotient.mk_surjective (pushoutRel uSharp) x
  rw [pushoutVOneMap_mk, pushoutEquivWittOfBijective_mk, mul_add]
  have hy : WittVector.verschiebung (1 : WittVector p R) *
      ((LinearEquiv.ofBijective uSharp hu).symm s).1 = 0 := by
    rw [← WittVector.verschiebung_mul_frobenius,
      WittVector.mem_frobeniusKer_iff.mp ((LinearEquiv.ofBijective uSharp hu).symm s).2,
      mul_zero, map_zero]
  rw [hy, add_zero]
end Pushout

section PushoutZero
/-- When `uSharp = 0`, `(pushout hF L 0).carrier ≃ₗ[W(R)] S × F_* W(R)` via
`[(w, s)] ↦ (s, F w)`. -/
noncomputable def pushoutEquivSplitOfZero
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (S : Type u) [AddCommGroup S] [Module (WittVector p R) S]
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L] :
    (pushout hF L (0 : WittVector.frobeniusKer p R →ₗ[WittVector p R] S)).carrier
      ≃ₗ[WittVector p R] (split (p := p) (R := R) S L (WittVector p R)).carrier :=
  let z : WittVector.frobeniusKer p R →ₗ[WittVector p R] S := 0
  LinearEquiv.ofBijective
    (Submodule.liftQ (pushoutRel z)
      ((LinearMap.snd (WittVector p R) (WittVector p R) S).prod
        ((WittVector.frobeniusLinearMap p R).comp
          (LinearMap.fst (WittVector p R) (WittVector p R) S)))
      (by
        rintro ⟨w, s⟩ hmem; rcases (mem_pushoutRel_iff z (w, s)).mp hmem with ⟨y, rfl, rfl⟩
        exact Prod.ext (by simp [z])
          (WittVector.FrobeniusPushforward.ext (WittVector.mem_frobeniusKer_iff.mp y.2))))
    ⟨fun x₁ x₂ h ↦ by
       obtain ⟨⟨w₁, s₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective (pushoutRel z) x₁
       obtain ⟨⟨w₂, s₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective (pushoutRel z) x₂
       change (s₁, WittVector.frobeniusLinearMap p R w₁) =
         (s₂, WittVector.frobeniusLinearMap p R w₂) at h
       have hs : s₁ = s₂ := congrArg Prod.fst h
       have hw : w₁ - w₂ ∈ WittVector.frobeniusKer p R := by
         rw [WittVector.mem_frobeniusKer_iff, map_sub, sub_eq_zero]
         exact congrArg (fun q ↦ q.2.val) h
       change Submodule.Quotient.mk (p := pushoutRel z) (w₁, s₁) =
         Submodule.Quotient.mk (p := pushoutRel z) (w₂, s₂)
       rw [Submodule.Quotient.eq]
       exact (mem_pushoutRel_iff z _).mpr ⟨⟨w₁ - w₂, hw⟩, rfl, by simp [z, hs]⟩,
     fun ⟨s, v⟩ ↦ by
       obtain ⟨w, hw⟩ := WittVector.frobeniusLinearMap_surjective p R hF v
       exact ⟨Submodule.Quotient.mk (w, s), Prod.ext rfl hw⟩⟩

@[simp, grind =] theorem pushoutEquivSplitOfZero_mk
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (S : Type u) [AddCommGroup S] [Module (WittVector p R) S]
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    (w : WittVector p R) (s : S) :
    pushoutEquivSplitOfZero hF S L (Submodule.Quotient.mk (w, s)) =
      (s, WittVector.frobeniusLinearMap p R w) := rfl
@[simp, grind =] theorem pushoutEquivSplitOfZero_symm_apply
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (S : Type u) [AddCommGroup S] [Module (WittVector p R) S]
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    (s : S) (w : WittVector p R) :
    (pushoutEquivSplitOfZero hF S L).symm (s, WittVector.frobeniusLinearMap p R w) =
      Submodule.Quotient.mk (w, s) :=
  (pushoutEquivSplitOfZero hF S L).injective <|
    (pushoutEquivSplitOfZero hF S L).apply_symm_apply (s, WittVector.frobeniusLinearMap p R w)

theorem pushoutVOneMap_zero_eq_verschiebung
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (S : Type u) [AddCommGroup S] [Module (WittVector p R) S]
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    (x : (pushout hF L (0 : WittVector.frobeniusKer p R →ₗ[WittVector p R] S)).carrier) :
    pushoutVOneMap hF L (0 : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) x =
      WittVector.verschiebung (pushoutEquivSplitOfZero hF S L x).2.val := by
  obtain ⟨⟨w, s⟩, rfl⟩ := Submodule.Quotient.mk_surjective
    (pushoutRel (0 : WittVector.frobeniusKer p R →ₗ[WittVector p R] S)) x
  rw [pushoutVOneMap_mk, pushoutEquivSplitOfZero_mk]
  change WittVector.verschiebung (1 : WittVector p R) * w =
    WittVector.verschiebung (WittVector.frobenius w)
  rw [← WittVector.verschiebung_mul_frobenius, one_mul]
end PushoutZero

/-- A morphism of admissible `W(R)`-modules `(sharpMap, toLinearMap, frobMap)`. -/
@[ext] structure Hom (M₁ M₂ : AdmissibleWittModule p R) where
  /-- The induced `W(R)`-linear map on `sharpSub`. -/
  sharpMap : M₁.sharpSub →ₗ[WittVector p R] M₂.sharpSub
  /-- The underlying `W(R)`-linear map on `carrier`. -/
  toLinearMap : M₁.carrier →ₗ[WittVector p R] M₂.carrier
  /-- The induced `W(R)`-linear map on `frobQuot`. -/
  frobMap : M₁.frobQuot →ₗ[WittVector p R] M₂.frobQuot
  /-- Left square commutativity: `toLinearMap ∘ incl₁ = incl₂ ∘ sharpMap`. -/
  incl_comp : toLinearMap ∘ₗ M₁.incl = M₂.incl ∘ₗ sharpMap
  /-- Right square commutativity: `proj₂ ∘ toLinearMap = F_*(frobMap) ∘ proj₁`. -/
  proj_comp : M₂.proj ∘ₗ toLinearMap = WittVector.FrobeniusPushforward.map frobMap ∘ₗ M₁.proj

namespace Hom
@[simp, grind =] theorem toLinearMap_incl {M₁ M₂ : AdmissibleWittModule p R}
    (f : M₁.Hom M₂) (y : M₁.sharpSub) : f.toLinearMap (M₁.incl y) = M₂.incl (f.sharpMap y) :=
  DFunLike.congr_fun f.incl_comp y
@[simp, grind =] theorem proj_toLinearMap_val {M₁ M₂ : AdmissibleWittModule p R}
    (f : M₁.Hom M₂) (x : M₁.carrier) :
    (M₂.proj (f.toLinearMap x)).val = f.frobMap (M₁.proj x).val :=
  congrArg WittVector.FrobeniusPushforward.val (DFunLike.congr_fun f.proj_comp x)
theorem sharpMap_eq_of_toLinearMap_eq {M₁ M₂ : AdmissibleWittModule p R}
    {f g : M₁.Hom M₂} (h : f.toLinearMap = g.toLinearMap) : f.sharpMap = g.sharpMap := by
  ext y; exact M₂.incl_injective (by rw [← f.toLinearMap_incl, ← g.toLinearMap_incl, h])
theorem frobMap_eq_of_toLinearMap_eq {M₁ M₂ : AdmissibleWittModule p R}
    {f g : M₁.Hom M₂} (h : f.toLinearMap = g.toLinearMap) : f.frobMap = g.frobMap := by
  ext z; obtain ⟨x, hx⟩ := M₁.proj_surjective ⟨z⟩
  have hval : (M₁.proj x).val = z := congrArg WittVector.FrobeniusPushforward.val hx
  rw [← hval, ← f.proj_toLinearMap_val, ← g.proj_toLinearMap_val, h]
/-- **Rigidity of admissible morphisms**: equality is determined by `toLinearMap`. -/
theorem ext_toLinearMap {M₁ M₂ : AdmissibleWittModule p R}
    {f g : M₁.Hom M₂} (h : f.toLinearMap = g.toLinearMap) : f = g :=
  Hom.ext (sharpMap_eq_of_toLinearMap_eq h) h (frobMap_eq_of_toLinearMap_eq h)
/-- Identity morphism on an admissible `W(R)`-module. -/
noncomputable def id (M : AdmissibleWittModule p R) : M.Hom M :=
  ⟨LinearMap.id, LinearMap.id, LinearMap.id, LinearMap.ext fun _ ↦ rfl, LinearMap.ext fun _ ↦ rfl⟩
/-- Composition of morphisms of admissible `W(R)`-modules. -/
noncomputable def comp {M₁ M₂ M₃ : AdmissibleWittModule p R}
    (g : M₂.Hom M₃) (f : M₁.Hom M₂) : M₁.Hom M₃ :=
  ⟨g.sharpMap ∘ₗ f.sharpMap, g.toLinearMap ∘ₗ f.toLinearMap, g.frobMap ∘ₗ f.frobMap,
   LinearMap.ext fun _ ↦ by simp,
   LinearMap.ext fun _ ↦ WittVector.FrobeniusPushforward.ext (by simp)⟩
@[simp, grind =] theorem id_toLinearMap (M : AdmissibleWittModule p R) :
    (id M).toLinearMap = LinearMap.id := rfl
@[simp, grind =] theorem comp_toLinearMap {M₁ M₂ M₃ : AdmissibleWittModule p R}
    (g : M₂.Hom M₃) (f : M₁.Hom M₂) :
    (g.comp f).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := rfl
@[simp] theorem id_comp {M₁ M₂ : AdmissibleWittModule p R} (f : M₁.Hom M₂) :
    (id M₂).comp f = f := ext_toLinearMap (LinearMap.id_comp f.toLinearMap)
@[simp] theorem comp_id {M₁ M₂ : AdmissibleWittModule p R} (f : M₁.Hom M₂) :
    f.comp (id M₁) = f := ext_toLinearMap (LinearMap.comp_id f.toLinearMap)
theorem comp_assoc {M₁ M₂ M₃ M₄ : AdmissibleWittModule p R}
    (h : M₃.Hom M₄) (g : M₂.Hom M₃) (f : M₁.Hom M₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext_toLinearMap (LinearMap.comp_assoc f.toLinearMap g.toLinearMap h.toLinearMap)
end Hom
end AdmissibleWittModule
end AdmissibleModules

section FilteredCartierWitt

/-- A **filtered Cartier–Witt divisor** over `R` (an `R`-point of `ℤ_p^𝒩`) consists of an
admissible `W(R)`-module `admissible`, a Cartier–Witt divisor `divisor` identified with
`admissible.frobQuot`, a generalized Cartier divisor `reesDivisor` over `R` identified with
`admissible.sharpLine`, and a `W(R)`-linear map `map : admissible.carrier →ₗ[W(R)] W(R)`
satisfying Frobenius compatibility `F (map x) = divisor.map (divisorEquiv (admissible.proj x).val)`
and zeroth-coordinate Rees compatibility
`(map (admissible.incl y)).coeff 0 = reesDivisor.map (reesEquiv (admissible.sharpCoeffZero y))`. -/
structure FilteredCartierWittDivisor (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] where
  /-- The underlying admissible `W(R)`-module. -/
  admissible : AdmissibleWittModule p R
  /-- The underlying Cartier–Witt divisor (the image in `WCart`). -/
  divisor : CartierWittDivisor p R
  /-- Identification of the Frobenius quotient `admissible.frobQuot` with `divisor.carrier`. -/
  divisorEquiv : admissible.frobQuot ≃ₗ[WittVector p R] divisor.carrier
  /-- The Rees generalized Cartier divisor over `R` (the image in `𝔸¹ / 𝔾_m`). -/
  reesDivisor : GeneralizedCartierDivisor R
  /-- Identification of `admissible.sharpLine` with `reesDivisor.carrier`. -/
  reesEquiv : admissible.sharpLine ≃ₗ[R] reesDivisor.carrier
  /-- The structural `W(R)`-linear map `admissible.carrier →ₗ[W(R)] W(R)`. -/
  map : admissible.carrier →ₗ[WittVector p R] WittVector p R
  /-- Compatibility with `WittVector.frobenius` and `divisor.map`. -/
  frob_comp : ∀ x : admissible.carrier,
    WittVector.frobenius (map x) = divisor.map (divisorEquiv (admissible.proj x).val)
  /-- Zeroth-coordinate compatibility with `reesDivisor.map` on `admissible.sharpSub`. -/
  sharp_coeff_zero_comp : ∀ y : admissible.sharpSub,
    (map (admissible.incl y)).coeff 0 = reesDivisor.map (reesEquiv (admissible.sharpCoeffZero y))

namespace FilteredCartierWittDivisor
variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R]

/-- The left square commutes automatically: `map (admissible.incl y) ∈ W(R)[F]`. -/
theorem map_incl_mem_frobeniusKer (F : FilteredCartierWittDivisor p R)
    (y : F.admissible.sharpSub) : F.map (F.admissible.incl y) ∈ WittVector.frobeniusKer p R := by
  rw [WittVector.mem_frobeniusKer_iff, F.frob_comp, F.admissible.proj_incl,
    WittVector.FrobeniusPushforward.val_zero, map_zero, map_zero]

/-- The induced `W(R)`-linear map `F.admissible.sharpSub →ₗ[W(R)] W(R)[F]`. -/
noncomputable def sharpMap (F : FilteredCartierWittDivisor p R) :
    F.admissible.sharpSub →ₗ[WittVector p R] WittVector.frobeniusKer p R where
  toFun y := ⟨F.map (F.admissible.incl y), F.map_incl_mem_frobeniusKer y⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
@[simp, grind =] theorem sharpMap_coe (F : FilteredCartierWittDivisor p R)
    (y : F.admissible.sharpSub) : (F.sharpMap y).1 = F.map (F.admissible.incl y) := rfl

/-- The **Hodge map** `i_Hod : B𝔾_m(R) → ℤ_p^𝒩(R)` over a `p`-nilpotent ring `R`, sending an
invertible `R`-module `L` to the split filtered Cartier–Witt divisor with
`divisor = CartierWittDivisor.deRham p R hpN`, zero Rees divisor `⟨L, 0⟩`, and
`map (y, w) = V(w.val)`. -/
noncomputable def hodgeRees (hpN : IsNilpotent (p : R))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L] :
    FilteredCartierWittDivisor p R where
  admissible := AdmissibleWittModule.split (WittVector.frobeniusKer p R) L (WittVector p R)
  divisor := CartierWittDivisor.deRham p R hpN
  divisorEquiv := LinearEquiv.refl (WittVector p R) (WittVector p R)
  reesDivisor := ⟨L, 0⟩
  reesEquiv := LinearEquiv.refl R L
  map := (WittVector.verschiebungLinearMap p R).comp
    (LinearMap.snd (WittVector p R) (WittVector.frobeniusKer p R)
      (WittVector.FrobeniusPushforward p R (WittVector p R)))
  frob_comp := fun x ↦ by
    change WittVector.frobenius (WittVector.verschiebung x.2.val) = (p : WittVector p R) * x.2.val
    rw [WittVector.frobenius_verschiebung, mul_comm]
  sharp_coeff_zero_comp := fun _ ↦ by
    change (WittVector.verschiebung (0 : WittVector p R)).coeff 0 = 0
    exact WittVector.verschiebung_coeff_zero 0

@[simp, grind =] theorem hodgeRees_reesDivisor (hpN : IsNilpotent (p : R))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L] :
    (hodgeRees (p := p) hpN L).reesDivisor = ⟨L, 0⟩ := rfl
@[simp, grind =] theorem hodgeRees_divisor (hpN : IsNilpotent (p : R))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L] :
    (hodgeRees (p := p) hpN L).divisor = CartierWittDivisor.deRham p R hpN := rfl
@[simp, grind =] theorem hodgeRees_map_apply (hpN : IsNilpotent (p : R))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    (y : WittVector.frobeniusKer p R)
    (w : WittVector.FrobeniusPushforward p R (WittVector p R)) :
    (hodgeRees (p := p) hpN L).map (y, w) = WittVector.verschiebung w.val := rfl

/-- For any generalized Cartier divisor `D` with `D.map = 0`, the Rees divisor of
`hodgeRees hpN D.carrier` equals `D`. -/
theorem hodgeRees_reesDivisor_eq_of_map_eq_zero (hpN : IsNilpotent (p : R))
    (D : GeneralizedCartierDivisor R) (h0 : D.map = 0) :
    (hodgeRees (p := p) hpN D.carrier).reesDivisor = D := by
  rw [hodgeRees_reesDivisor]; cases D with | mk _ _ => dsimp at h0; rw [h0]

/-- Principal Hodge-filtered de Rham map associated to `a : R`, with `reesDivisor = principal a`
and structural map `(y, w) ↦ [a] * y.1 + V(w.val)` so that `F(map (y, w)) = p * w.val` and
`(map (y, w)).coeff 0 = a * y.1.coeff 0`. -/
noncomputable def deRhamReesPrincipal (hpN : IsNilpotent (p : R)) (a : R) :
    FilteredCartierWittDivisor p R where
  admissible := AdmissibleWittModule.split (WittVector.frobeniusKer p R) R (WittVector p R)
    (WittVector.frobeniusKerCoeffZero p R)
  divisor := CartierWittDivisor.deRham p R hpN
  divisorEquiv := LinearEquiv.refl (WittVector p R) (WittVector p R)
  reesDivisor := GeneralizedCartierDivisor.principal a
  reesEquiv := LinearEquiv.refl R R
  map :=
    ((WittVector.teichmuller p a • (WittVector.frobeniusKer p R).subtype).comp
      (LinearMap.fst (WittVector p R) (WittVector.frobeniusKer p R)
        (WittVector.FrobeniusPushforward p R (WittVector p R)))) +
    ((WittVector.verschiebungLinearMap p R).comp
      (LinearMap.snd (WittVector p R) (WittVector.frobeniusKer p R)
        (WittVector.FrobeniusPushforward p R (WittVector p R))))
  frob_comp := fun ⟨y, w⟩ ↦ by
    change WittVector.frobenius (WittVector.teichmuller p a * y.1 +
      WittVector.verschiebung w.val) = (p : WittVector p R) * w.val
    rw [map_add, map_mul, WittVector.mem_frobeniusKer_iff.mp y.2, mul_zero, zero_add,
      WittVector.frobenius_verschiebung, mul_comm]
  sharp_coeff_zero_comp := fun y ↦ by
    change (WittVector.teichmuller p a * y.1 + WittVector.verschiebung 0).coeff 0 = a * y.1.coeff 0
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero,
      WittVector.verschiebung_coeff_zero, add_zero]

@[simp, grind =] theorem deRhamReesPrincipal_reesDivisor (hpN : IsNilpotent (p : R)) (a : R) :
    (deRhamReesPrincipal (p := p) hpN a).reesDivisor = GeneralizedCartierDivisor.principal a := rfl
@[simp, grind =] theorem deRhamReesPrincipal_map_apply (hpN : IsNilpotent (p : R)) (a : R)
    (y : WittVector.frobeniusKer p R)
    (w : WittVector.FrobeniusPushforward p R (WittVector p R)) :
    (deRhamReesPrincipal (p := p) hpN a).map (y, w) =
      WittVector.teichmuller p a * y.1 + WittVector.verschiebung w.val := rfl

/-- Zeroth Witt coordinate of `(deRhamReesPrincipal hpN a).map (y, w)`. -/
@[grind =] theorem deRhamReesPrincipal_map_coeff_zero (hpN : IsNilpotent (p : R)) (a : R)
    (y : WittVector.frobeniusKer p R)
    (w : WittVector.FrobeniusPushforward p R (WittVector p R)) :
    ((deRhamReesPrincipal (p := p) hpN a).map (y, w)).coeff 0 = a * y.1.coeff 0 := by
  rw [deRhamReesPrincipal_map_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
    WittVector.teichmuller_coeff_zero, WittVector.verschiebung_coeff_zero, add_zero]

/-- **Open immersion `j_{dR} : WCart → ℤ_p^𝒩` on principal Cartier–Witt divisors**: for any ring
`R` with surjective Witt Frobenius `hF` and any principal Cartier–Witt divisor `ξ`, this attaches
the pullback admissible module `M_ξ = {(w, x) ∈ W(R) × F_* W(R) | F(w) = ξ * x.val}` with
structural map `(w, x) ↦ w`, underlying Cartier–Witt divisor `principal ξ`, and unit Rees divisor
`principal 1`. -/
noncomputable def ofPrincipalCartierWitt
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (ξ : WittVector p R) (h0 : IsNilpotent (ξ.coeff 0)) (h1 : ξ.IsDistinguished) :
    FilteredCartierWittDivisor p R where
  admissible := AdmissibleWittModule.pullbackPrincipal hF ξ
  divisor := CartierWittDivisor.principal ξ h0 h1
  divisorEquiv := LinearEquiv.refl (WittVector p R) (WittVector p R)
  reesDivisor := GeneralizedCartierDivisor.principal (1 : R)
  reesEquiv := LinearEquiv.refl R R
  map := (LinearMap.fst (WittVector p R) (WittVector p R)
      (WittVector.FrobeniusPushforward p R (WittVector p R))).comp
    (AdmissibleWittModule.pullbackPrincipalSubmodule ξ).subtype
  frob_comp := fun z ↦ (AdmissibleWittModule.mem_pullbackPrincipalSubmodule_iff ξ z.1).mp z.2
  sharp_coeff_zero_comp := fun y ↦ by
    change y.1.coeff 0 = (1 : R) * y.1.coeff 0; rw [one_mul]

@[simp, grind =] theorem ofPrincipalCartierWitt_divisor
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (ξ : WittVector p R) (h0 : IsNilpotent (ξ.coeff 0)) (h1 : ξ.IsDistinguished) :
    (ofPrincipalCartierWitt hF ξ h0 h1).divisor = CartierWittDivisor.principal ξ h0 h1 := rfl
@[simp, grind =] theorem ofPrincipalCartierWitt_reesDivisor
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (ξ : WittVector p R) (h0 : IsNilpotent (ξ.coeff 0)) (h1 : ξ.IsDistinguished) :
    (ofPrincipalCartierWitt hF ξ h0 h1).reesDivisor =
      GeneralizedCartierDivisor.principal (1 : R) := rfl
@[simp, grind =] theorem ofPrincipalCartierWitt_map_apply
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (ξ : WittVector p R) (h0 : IsNilpotent (ξ.coeff 0)) (h1 : ξ.IsDistinguished)
    (z : (AdmissibleWittModule.pullbackPrincipal hF ξ).carrier) :
    (ofPrincipalCartierWitt hF ξ h0 h1).map z = z.1.1 := rfl

/-- The image of `(ofPrincipalCartierWitt hF ξ h0 h1).map` equals the Frobenius preimage of
`(CartierWittDivisor.principal ξ h0 h1).ideal`. -/
theorem range_ofPrincipalCartierWitt_map
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (ξ : WittVector p R) (h0 : IsNilpotent (ξ.coeff 0)) (h1 : ξ.IsDistinguished) :
    LinearMap.range (ofPrincipalCartierWitt hF ξ h0 h1).map =
      (CartierWittDivisor.principal ξ h0 h1).ideal.comap
        (WittVector.frobenius (p := p) (R := R)) := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨w', x⟩, hwx⟩, rfl⟩
    exact ⟨x.val, ((AdmissibleWittModule.mem_pullbackPrincipalSubmodule_iff ξ (w', x)).mp hwx).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨(w, ⟨x⟩), (AdmissibleWittModule.mem_pullbackPrincipalSubmodule_iff ξ (w, ⟨x⟩)).mpr
      hx.symm⟩, rfl⟩

/-- **Frobenius quotient equivalence for `j_{dR}`**: surjective Witt Frobenius induces a canonical
ring isomorphism `W(R) ⧸ range(d_{j_{dR}(ξ)}) ≃+* W(R) ⧸ (ξ)`. -/
noncomputable def ofPrincipalCartierWittQuotientEquiv
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (ξ : WittVector p R) (h0 : IsNilpotent (ξ.coeff 0)) (h1 : ξ.IsDistinguished) :
    (WittVector p R ⧸ LinearMap.range (ofPrincipalCartierWitt hF ξ h0 h1).map) ≃+*
      (CartierWittDivisor.principal ξ h0 h1).quotientRing := by
  let φ : WittVector p R →+* (CartierWittDivisor.principal ξ h0 h1).quotientRing :=
    (Ideal.Quotient.mk (CartierWittDivisor.principal ξ h0 h1).ideal).comp
      (WittVector.frobenius (p := p) (R := R))
  have hker : RingHom.ker φ = LinearMap.range (ofPrincipalCartierWitt hF ξ h0 h1).map := by
    rw [range_ofPrincipalCartierWitt_map]; ext w
    simp [φ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  exact (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hF))

@[simp, grind =] theorem ofPrincipalCartierWittQuotientEquiv_mk
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (ξ : WittVector p R) (h0 : IsNilpotent (ξ.coeff 0)) (h1 : ξ.IsDistinguished)
    (w : WittVector p R) :
    ofPrincipalCartierWittQuotientEquiv hF ξ h0 h1 (Ideal.Quotient.mk _ w) =
      Ideal.Quotient.mk (CartierWittDivisor.principal ξ h0 h1).ideal (WittVector.frobenius w) := rfl

/-- **Exact comparison isomorphism between `i_{dR,+}(1)` and `j_{dR}(p)`**: over any `p`-nilpotent
ring `R` with surjective Witt Frobenius `hF`, `(y, x) ↦ (y.1 + V(x.val), x)` defines a `W(R)`-linear
equivalence between `(deRhamReesPrincipal hpN 1).admissible` and
`(ofPrincipalCartierWitt hF p ...).admissible` intertwining `incl`, `proj`, and `map`. -/
noncomputable def deRhamReesPrincipalOneEquivPullbackPrincipal (hpN : IsNilpotent (p : R))
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R))) :
    (deRhamReesPrincipal (p := p) hpN (1 : R)).admissible.carrier ≃ₗ[WittVector p R]
      (ofPrincipalCartierWitt (p := p) (R := R) hF (p : WittVector p R)
        ((GeneralizedCartierDivisor.isCartierWitt_principal_iff (p := p)).mp
          (GeneralizedCartierDivisor.isCartierWitt_principal_natCast_p_iff.mpr hpN)).1
        ((GeneralizedCartierDivisor.isCartierWitt_principal_iff (p := p)).mp
          (GeneralizedCartierDivisor.isCartierWitt_principal_natCast_p_iff.mpr hpN)).2
      ).admissible.carrier := by
  let M₁ := WittVector.frobeniusKer p R × WittVector.FrobeniusPushforward p R (WittVector p R)
  let M₂ := AdmissibleWittModule.pullbackPrincipalSubmodule (p := p) (R := R) (p : WittVector p R)
  let fst₁ := LinearMap.fst (WittVector p R) (WittVector.frobeniusKer p R)
    (WittVector.FrobeniusPushforward p R (WittVector p R))
  let snd₁ := LinearMap.snd (WittVector p R) (WittVector.frobeniusKer p R)
    (WittVector.FrobeniusPushforward p R (WittVector p R))
  let fst₂ := LinearMap.fst (WittVector p R) (WittVector p R)
    (WittVector.FrobeniusPushforward p R (WittVector p R))
  let snd₂ := LinearMap.snd (WittVector p R) (WittVector p R)
    (WittVector.FrobeniusPushforward p R (WittVector p R))
  let f' : M₁ →ₗ[WittVector p R] M₂ :=
    (((WittVector.frobeniusKer p R).subtype.comp fst₁ +
      (WittVector.verschiebungLinearMap p R).comp snd₁).prod snd₁).codRestrict M₂ fun z ↦ by
      rw [AdmissibleWittModule.mem_pullbackPrincipalSubmodule_iff]
      change WittVector.frobenius (z.1.1 + WittVector.verschiebung z.2.val) =
        (p : WittVector p R) * z.2.val
      rw [map_add, WittVector.mem_frobeniusKer_iff.mp z.1.2, zero_add,
        WittVector.frobenius_verschiebung, mul_comm]
  let g : M₂ →ₗ[WittVector p R] M₁ :=
    (((fst₂ - (WittVector.verschiebungLinearMap p R).comp snd₂).comp M₂.subtype).codRestrict
      (WittVector.frobeniusKer p R) fun z ↦ by
        rw [WittVector.mem_frobeniusKer_iff]
        change WittVector.frobenius (z.1.1 - WittVector.verschiebung z.1.2.val) = 0
        rw [map_sub, (AdmissibleWittModule.mem_pullbackPrincipalSubmodule_iff _ _).mp z.2,
          WittVector.frobenius_verschiebung, mul_comm, sub_self]).prod (snd₂.comp M₂.subtype)
  exact LinearEquiv.ofLinearMap f' g
    (LinearMap.ext fun z ↦ Subtype.ext <| Prod.ext (sub_add_cancel z.1.1 _) rfl)
    (LinearMap.ext fun z ↦ Prod.ext (Subtype.ext <| add_sub_cancel_right z.1.1 _) rfl)

/-- `deRhamReesPrincipalOneEquivPullbackPrincipal` intertwines `incl`, `proj`, and `map` between
`deRhamReesPrincipal hpN 1` and `ofPrincipalCartierWitt hF p`. -/
theorem deRhamReesPrincipalOneEquivPullbackPrincipal_compat
    (hpN : IsNilpotent (p : R))
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R))) :
    let hcw := (GeneralizedCartierDivisor.isCartierWitt_principal_iff (p := p)).mp
      (GeneralizedCartierDivisor.isCartierWitt_principal_natCast_p_iff.mpr hpN)
    let e := deRhamReesPrincipalOneEquivPullbackPrincipal (p := p) hpN hF
    let F₁ := deRhamReesPrincipal (p := p) hpN (1 : R)
    let F₂ := ofPrincipalCartierWitt (p := p) (R := R) hF (p : WittVector p R) hcw.1 hcw.2
    (∀ y, e (F₁.admissible.incl y) = F₂.admissible.incl y) ∧
      (∀ z, F₂.admissible.proj (e z) = F₁.admissible.proj z) ∧
      (∀ z, F₂.map (e z) = F₁.map z) := by
  refine ⟨fun y ↦ Subtype.ext <| Prod.ext ?_ rfl, fun _ ↦ rfl, fun ⟨y, x⟩ ↦ ?_⟩
  · change y.1 + WittVector.verschiebung (0 : WittVector p R) = y.1
    rw [map_zero, add_zero]
  · change y.1 + WittVector.verschiebung x.val =
      WittVector.teichmuller p (1 : R) * y.1 + WittVector.verschiebung x.val
    rw [map_one, one_mul]

/-- Filtered Cartier–Witt divisor on `AdmissibleWittModule.pushout hF R uSharp` with `V(1)` map,
`divisor = CartierWittDivisor.deRham`, and `reesDivisor = principal 0`. -/
noncomputable def pushoutVOne (hpN : IsNilpotent (p : R))
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    {S : Type u} [AddCommGroup S] [Module (WittVector p R) S]
    (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) :
    FilteredCartierWittDivisor p R where
  admissible := AdmissibleWittModule.pushout hF R uSharp
  divisor := CartierWittDivisor.deRham p R hpN
  divisorEquiv := LinearEquiv.refl (WittVector p R) (WittVector p R)
  reesDivisor := GeneralizedCartierDivisor.principal (0 : R)
  reesEquiv := LinearEquiv.refl R R
  map := AdmissibleWittModule.pushoutVOneMap hF R uSharp
  frob_comp := AdmissibleWittModule.frobenius_pushoutVOneMap hF R uSharp
  sharp_coeff_zero_comp := fun _ ↦ by
    change (WittVector.verschiebung (1 : WittVector p R) * 0).coeff 0 = (0 : R) * 0; simp

@[grind =] theorem pushoutVOne_admissible (hpN : IsNilpotent (p : R))
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    {S : Type u} [AddCommGroup S] [Module (WittVector p R) S]
    (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) :
    (pushoutVOne hpN hF uSharp).admissible = AdmissibleWittModule.pushout hF R uSharp := rfl
@[simp, grind =] theorem pushoutVOne_divisor (hpN : IsNilpotent (p : R))
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    {S : Type u} [AddCommGroup S] [Module (WittVector p R) S]
    (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) :
    (pushoutVOne hpN hF uSharp).divisor = CartierWittDivisor.deRham p R hpN := rfl
@[simp, grind =] theorem pushoutVOne_reesDivisor (hpN : IsNilpotent (p : R))
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    {S : Type u} [AddCommGroup S] [Module (WittVector p R) S]
    (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) :
    (pushoutVOne hpN hF uSharp).reesDivisor = GeneralizedCartierDivisor.principal (0 : R) := rfl
@[simp, grind =] theorem pushoutVOne_map_mk (hpN : IsNilpotent (p : R))
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    {S : Type u} [AddCommGroup S] [Module (WittVector p R) S]
    (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) (w : WittVector p R) (s : S) :
    (pushoutVOne hpN hF uSharp).map (Submodule.Quotient.mk (w, s)) =
      WittVector.verschiebung (1 : WittVector p R) * w := rfl

/-- The **open locus `t ≠ 0`** in `ℤ_p^𝒩(R)`: `F.reesDivisor.ideal = ⊤`. -/
def IsUnitRees (F : FilteredCartierWittDivisor p R) : Prop := F.reesDivisor.ideal = ⊤
theorem isUnitRees_def (F : FilteredCartierWittDivisor p R) :
    F.IsUnitRees = (F.reesDivisor.ideal = ⊤) := rfl
@[grind =] theorem isUnitRees_iff {F : FilteredCartierWittDivisor p R} :
    F.IsUnitRees ↔ F.reesDivisor.ideal = ⊤ := Iff.rfl

/-- The **closed locus `t = 0`** in `ℤ_p^𝒩(R)`: `F.reesDivisor.map = 0`. -/
def IsZeroRees (F : FilteredCartierWittDivisor p R) : Prop := F.reesDivisor.map = 0
theorem isZeroRees_def (F : FilteredCartierWittDivisor p R) :
    F.IsZeroRees = (F.reesDivisor.map = 0) := rfl
@[grind =] theorem isZeroRees_iff {F : FilteredCartierWittDivisor p R} :
    F.IsZeroRees ↔ F.reesDivisor.map = 0 := Iff.rfl

private theorem principal_map_eq_zero_iff (a : R) :
    (GeneralizedCartierDivisor.principal a).map = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun ha ↦ LinearMap.ext fun r ↦ ?_⟩
  · have h1 : a * 1 = 0 := DFunLike.congr_fun h (1 : R); simpa only [mul_one] using h1
  · let r' : R := r; change a * r' = 0; rw [ha, zero_mul]

theorem isZeroRees_hodgeRees (hpN : IsNilpotent (p : R))
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L] :
    (hodgeRees (p := p) hpN L).IsZeroRees := rfl
@[simp, grind =] theorem isUnitRees_deRhamReesPrincipal_iff (hpN : IsNilpotent (p : R)) (a : R) :
    (deRhamReesPrincipal (p := p) hpN a).IsUnitRees ↔ IsUnit a := by
  rw [isUnitRees_iff, deRhamReesPrincipal_reesDivisor, GeneralizedCartierDivisor.ideal_principal,
    Ideal.span_singleton_eq_top]
@[simp, grind =] theorem isZeroRees_deRhamReesPrincipal_iff (hpN : IsNilpotent (p : R)) (a : R) :
    (deRhamReesPrincipal (p := p) hpN a).IsZeroRees ↔ a = 0 := principal_map_eq_zero_iff a
@[simp] theorem isUnitRees_ofPrincipalCartierWitt
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    (ξ : WittVector p R) (h0 : IsNilpotent (ξ.coeff 0)) (h1 : ξ.IsDistinguished) :
    (ofPrincipalCartierWitt hF ξ h0 h1).IsUnitRees := by
  rw [isUnitRees_iff, ofPrincipalCartierWitt_reesDivisor, GeneralizedCartierDivisor.ideal_principal,
    Ideal.span_singleton_eq_top]; exact isUnit_one
@[simp] theorem isZeroRees_pushoutVOne (hpN : IsNilpotent (p : R))
    (hF : Function.Surjective (WittVector.frobenius (p := p) (R := R)))
    {S : Type u} [AddCommGroup S] [Module (WittVector p R) S]
    (uSharp : WittVector.frobeniusKer p R →ₗ[WittVector p R] S) :
    (pushoutVOne hpN hF uSharp).IsZeroRees := (principal_map_eq_zero_iff (0 : R)).mpr rfl

/-- Over a nontrivial ring, the open locus `IsUnitRees` and closed locus `IsZeroRees` are disjoint.
-/
theorem not_isUnitRees_of_isZeroRees [Nontrivial R] {F : FilteredCartierWittDivisor p R}
    (h0 : F.IsZeroRees) : ¬ F.IsUnitRees := by
  rw [isUnitRees_iff, Ideal.eq_top_iff_one, GeneralizedCartierDivisor.mem_ideal_iff]
  rintro ⟨x, hx⟩
  exact zero_ne_one ((by simpa only [LinearMap.zero_apply] using DFunLike.congr_fun h0 x :
    F.reesDivisor.map x = 0).symm.trans hx)
end FilteredCartierWittDivisor
end FilteredCartierWitt

section ConeQuotient
variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R]
  {S : Type u} [AddCommGroup S] [Module (WittVector p R) S]

/-- The combined `W(R)`-linear cone map `(g, V) : S × F_* W(R) →ₗ[W(R)] W(R)`. -/
noncomputable def coneMap (g : S →ₗ[WittVector p R] WittVector p R) :
    S × WittVector.FrobeniusPushforward p R (WittVector p R) →ₗ[WittVector p R] WittVector p R :=
  g.coprod (WittVector.verschiebungLinearMap p R)
theorem coneMap_def (g : S →ₗ[WittVector p R] WittVector p R) :
    coneMap g = g.coprod (WittVector.verschiebungLinearMap p R) := rfl
@[simp, grind =] theorem coneMap_apply (g : S →ₗ[WittVector p R] WittVector p R) (s : S)
    (w : WittVector.FrobeniusPushforward p R (WittVector p R)) :
    coneMap g (s, w) = g s + WittVector.verschiebung w.val := rfl

/-- The ideal in `R` generated by the zeroth Witt coordinates `(g s).coeff 0`. -/
def coneCoeffZeroIdeal (g : S →ₗ[WittVector p R] WittVector p R) : Ideal R :=
  Ideal.span (Set.range fun s : S ↦ (g s).coeff 0)
theorem coneCoeffZeroIdeal_def (g : S →ₗ[WittVector p R] WittVector p R) :
    coneCoeffZeroIdeal g = Ideal.span (Set.range fun s : S ↦ (g s).coeff 0) := rfl

theorem mem_coneCoeffZeroIdeal_iff (g : S →ₗ[WittVector p R] WittVector p R) (r : R) :
    r ∈ coneCoeffZeroIdeal g ↔ ∃ s : S, (g s).coeff 0 = r := by
  refine ⟨fun hr ↦ ?_, fun ⟨s, hs⟩ ↦ Ideal.subset_span ⟨s, hs⟩⟩
  refine Submodule.span_induction (p := fun x _ ↦ ∃ s : S, (g s).coeff 0 = x)
    (by rintro _ ⟨s, rfl⟩; exact ⟨s, rfl⟩) ⟨0, by simp⟩
    (by
      rintro _ _ _ _ ⟨s₁, rfl⟩ ⟨s₂, rfl⟩
      exact ⟨s₁ + s₂, by rw [map_add, WittVector.add_coeff_zero]⟩)
    (by
      rintro c _ _ ⟨s, rfl⟩; refine ⟨WittVector.teichmuller p c • s, ?_⟩
      rw [map_smul, smul_eq_mul, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero,
        smul_eq_mul]) hr

/-- The image of `coneMap g` equals the preimage of `coneCoeffZeroIdeal g` under `constantCoeff`. -/
theorem range_coneMap_eq_comap_coneCoeffZeroIdeal (g : S →ₗ[WittVector p R] WittVector p R) :
    LinearMap.range (coneMap g) =
      (coneCoeffZeroIdeal g).comap (WittVector.constantCoeff (p := p) (R := R)) := by
  ext w
  simp only [LinearMap.mem_range, Ideal.mem_comap, WittVector.constantCoeff_apply,
    mem_coneCoeffZeroIdeal_iff]
  refine ⟨fun ⟨⟨s, v⟩, hw⟩ ↦ ⟨s, by
      rw [← hw, coneMap_apply, WittVector.add_coeff_zero, WittVector.verschiebung_coeff_zero,
        add_zero]⟩,
    fun ⟨s, hs⟩ ↦ ?_⟩
  have hdiff : w - g s ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := R)) := by
    change (w - g s).coeff 0 = 0; rw [WittVector.sub_coeff_zero, hs, sub_self]
  rw [← WittVector.range_verschiebungLinearMap_eq_ker_constantCoeff] at hdiff
  obtain ⟨v, hv⟩ := hdiff
  exact ⟨(s, v), by rw [coneMap_apply, ← WittVector.verschiebungLinearMap_apply, hv]; abel⟩

/-- **Cone quotient equivalence**: `W(R) ⧸ range (g, V) ≃+* R ⧸ coneCoeffZeroIdeal g`. -/
noncomputable def coneQuotientEquiv (g : S →ₗ[WittVector p R] WittVector p R) :
    (WittVector p R ⧸ LinearMap.range (coneMap g)) ≃+* (R ⧸ coneCoeffZeroIdeal g) := by
  let φ : WittVector p R →+* R ⧸ coneCoeffZeroIdeal g :=
    (Ideal.Quotient.mk (coneCoeffZeroIdeal g)).comp (WittVector.constantCoeff (p := p) (R := R))
  have hker : RingHom.ker φ = LinearMap.range (coneMap g) := by
    rw [range_coneMap_eq_comap_coneCoeffZeroIdeal]; ext w
    simp [φ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  exact (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (Ideal.Quotient.mk_surjective.comp (WittVector.constantCoeff_surjective p)))

@[simp, grind =] theorem coneQuotientEquiv_mk (g : S →ₗ[WittVector p R] WittVector p R)
    (w : WittVector p R) :
    coneQuotientEquiv g (Ideal.Quotient.mk (LinearMap.range (coneMap g)) w) =
      Ideal.Quotient.mk (coneCoeffZeroIdeal g) (w.coeff 0) := rfl
@[simp, grind =] theorem coneQuotientEquiv_symm_mk (g : S →ₗ[WittVector p R] WittVector p R)
    (r : R) :
    (coneQuotientEquiv g).symm (Ideal.Quotient.mk (coneCoeffZeroIdeal g) r) =
      Ideal.Quotient.mk (LinearMap.range (coneMap g)) (WittVector.teichmuller p r) :=
  (coneQuotientEquiv g).injective <| by
    rw [RingEquiv.apply_symm_apply, coneQuotientEquiv_mk, WittVector.teichmuller_coeff_zero]
end ConeQuotient

section SemiperfectWitness

/-- The truncation ideal `(t^{≥ 1}) ⊆ 𝔽_p[t^{ℚ≥0}]` of elements vanishing on exponents `q < 1`. -/
def semiperfectTruncatedIdeal (p : ℕ) [Fact p.Prime] : Ideal (AddMonoidAlgebra (ZMod p) NNRat) where
  carrier := { f | ∀ q : NNRat, q < 1 → f.coeff q = 0 }
  zero_mem' q _ := by simp
  add_mem' {f g} hf hg q hq := by simp [hf q hq, hg q hq]
  smul_mem' c {f} hf q hq := by
    classical
    change (c * f).coeff q = 0
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun _ _ ↦ by
      rw [Finsupp.sum]; refine Finset.sum_eq_zero fun q₂ hq₂ ↦ ?_
      split_ifs with hsum
      · exact absurd (hf q₂ (lt_of_le_of_lt (hsum ▸ le_add_of_nonneg_left zero_le) hq))
          (Finsupp.mem_support_iff.mp hq₂)
      · rfl

@[simp, grind =] theorem mem_semiperfectTruncatedIdeal_iff (p : ℕ) [Fact p.Prime]
    {f : AddMonoidAlgebra (ZMod p) NNRat} :
    f ∈ semiperfectTruncatedIdeal p ↔ ∀ q : NNRat, q < 1 → f.coeff q = 0 := Iff.rfl

/-- The truncated semiperfect `𝔽_p`-algebra `𝔽_p[t^{ℚ≥0}] ⧸ (t^{≥ 1})`. -/
def SemiperfectTruncated (p : ℕ) [Fact p.Prime] : Type :=
  AddMonoidAlgebra (ZMod p) NNRat ⧸ semiperfectTruncatedIdeal p

namespace SemiperfectTruncated
variable (p : ℕ) [hp : Fact p.Prime]

noncomputable instance instCommRing : CommRing (SemiperfectTruncated p) :=
  inferInstanceAs (CommRing (AddMonoidAlgebra (ZMod p) NNRat ⧸ semiperfectTruncatedIdeal p))

/-- Constant-term evaluation `SemiperfectTruncated p →+* ZMod p` sending `t^q ↦ 0` for `q > 0`. -/
noncomputable def evalZero : SemiperfectTruncated p →+* ZMod p :=
  let g : Multiplicative NNRat →* ZMod p :=
    { toFun := fun q ↦ if Multiplicative.toAdd q = 0 then 1 else 0
      map_one' := by simp
      map_mul' := fun a b ↦ by simp only [toAdd_mul, add_eq_zero]; split_ifs <;> simp_all }
  let ev : AddMonoidAlgebra (ZMod p) NNRat →+* ZMod p :=
    AddMonoidAlgebra.liftNCRingHom (RingHom.id (ZMod p)) g (fun _ _ ↦ Commute.all _ _)
  Ideal.Quotient.lift (semiperfectTruncatedIdeal p) ev fun f hf ↦ by
    have hev : ev f = f.coeff 0 := by
      refine AddMonoidAlgebra.induction_linear f (by simp)
        (fun f₁ f₂ h₁ h₂ ↦ by rw [map_add, h₁, h₂]; simp) (fun q c ↦ ?_)
      dsimp only [ev, g]
      rw [AddMonoidAlgebra.liftNCRingHom_single, RingHom.id_apply, AddMonoidAlgebra.coeff_single]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Finsupp.single_apply]
      split_ifs <;> simp
    rw [hev]; exact (mem_semiperfectTruncatedIdeal_iff p).mp hf 0 zero_lt_one

instance instNontrivial : Nontrivial (SemiperfectTruncated p) :=
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.out.ne_one
  ⟨⟨1, 0, fun h ↦ (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrArg (evalZero p) h)⟩⟩

instance instCharP : CharP (SemiperfectTruncated p) p := by
  let φ : ZMod p →+* SemiperfectTruncated p :=
    (Ideal.Quotient.mk (semiperfectTruncatedIdeal p)).comp
      (AddMonoidAlgebra.singleZeroRingHom (R := ZMod p) (M := NNRat))
  exact (φ.charP_iff_charP p).mp inferInstance

/-- The ring Frobenius `x ↦ x ^ p` on `SemiperfectTruncated p` is surjective. -/
theorem frobenius_surjective : Function.Surjective (frobenius (SemiperfectTruncated p) p) := by
  have : CharP (AddMonoidAlgebra (ZMod p) NNRat) p :=
    charP_of_injective_ringHom
      (f := AddMonoidAlgebra.singleZeroRingHom (R := ZMod p) (M := NNRat))
      (fun _ _ h ↦ by
        simpa using congrArg (fun z : AddMonoidAlgebra (ZMod p) NNRat ↦ z.coeff 0) h) p
  intro x; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Ideal.Quotient.mk (semiperfectTruncatedIdeal p)
    (AddMonoidAlgebra.mapDomain (fun q : NNRat ↦ q / (p : NNRat)) f), ?_⟩
  change (Ideal.Quotient.mk (semiperfectTruncatedIdeal p)
    (AddMonoidAlgebra.mapDomain (fun q : NNRat ↦ q / (p : NNRat)) f)) ^ p = _
  rw [← map_pow]; congr 1
  have hpne : (p : NNRat) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine AddMonoidAlgebra.induction_linear f (by simp [zero_pow hp.out.ne_zero])
    (fun _ _ h₁ h₂ ↦ by rw [AddMonoidAlgebra.mapDomain_add, add_pow_char, h₁, h₂])
    (fun q _ ↦ by rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow, nsmul_eq_mul,
      mul_div_cancel₀ q hpne, ZMod.pow_card])

theorem wittFrobenius_surjective :
    Function.Surjective (WittVector.frobenius (p := p) (R := SemiperfectTruncated p)) :=
  WittVector.frobenius_surjective_of_surjective_frobenius p (SemiperfectTruncated p)
    (frobenius_surjective p)

/-- The image of `t^{1/p}` in `SemiperfectTruncated p`, nonzero with `p`-th power `0`. -/
noncomputable def rootElem : SemiperfectTruncated p :=
  Ideal.Quotient.mk (semiperfectTruncatedIdeal p)
    (AddMonoidAlgebra.single ((1 : NNRat) / (p : NNRat)) (1 : ZMod p))

theorem rootElem_ne_zero : rootElem p ≠ 0 := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.out.ne_one
  intro h
  have hlt : (1 : NNRat) / (p : NNRat) < 1 :=
    (div_lt_one (zero_lt_one.trans (by exact_mod_cast hp.out.one_lt : (1 : NNRat) < p))).mpr
      (by exact_mod_cast hp.out.one_lt)
  have h0 := (mem_semiperfectTruncatedIdeal_iff p).mp (Ideal.Quotient.eq_zero_iff_mem.mp h) _ hlt
  simp at h0

theorem rootElem_pow_p : (rootElem p) ^ p = 0 := by
  change (Ideal.Quotient.mk (semiperfectTruncatedIdeal p)
    (AddMonoidAlgebra.single ((1 : NNRat) / (p : NNRat)) (1 : ZMod p))) ^ p = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, AddMonoidAlgebra.single_pow, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero), one_pow]
  intro q hq; simp [ne_of_gt hq]

/-- The Teichmüller lift `[rootElem p]` in `W(SemiperfectTruncated p)[F]`. -/
noncomputable def teichmullerRoot : WittVector.frobeniusKer p (SemiperfectTruncated p) :=
  ⟨WittVector.teichmuller p (rootElem p), by
    rw [WittVector.mem_frobeniusKer_iff]; ext n
    rw [WittVector.coeff_frobenius_charP, WittVector.zero_coeff]
    cases n with
    | zero => rw [WittVector.teichmuller_coeff_zero, rootElem_pow_p]
    | succ k => rw [WittVector.teichmuller_coeff_pos p (rootElem p) (k + 1) (Nat.succ_pos k),
        zero_pow hp.out.ne_zero]⟩

theorem teichmullerRoot_ne_zero : teichmullerRoot p ≠ 0 := fun h ↦ rootElem_ne_zero p <| by
  simpa [teichmullerRoot] using
    congrArg (fun x : WittVector.frobeniusKer p (SemiperfectTruncated p) ↦ x.1.coeff 0) h

instance instNontrivialFrobeniusKer :
    Nontrivial (WittVector.frobeniusKer p (SemiperfectTruncated p)) :=
  ⟨⟨teichmullerRoot p, 0, teichmullerRoot_ne_zero p⟩⟩

theorem rootElem_mem_frobeniusKerCoeffZeroIdeal :
    rootElem p ∈ WittVector.frobeniusKerCoeffZeroIdeal p (SemiperfectTruncated p) :=
  WittVector.mem_frobeniusKerCoeffZeroIdeal_iff.mpr
    ⟨teichmullerRoot p, WittVector.teichmuller_coeff_zero p (rootElem p)⟩

/-- `WittVector.frobeniusKerCoeffZeroIdeal p (SemiperfectTruncated p)` is proper (`≠ ⊤`). -/
theorem frobeniusKerCoeffZeroIdeal_ne_top :
    WittVector.frobeniusKerCoeffZeroIdeal p (SemiperfectTruncated p) ≠ ⊤ := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.out.ne_one
  intro htop
  obtain ⟨y, hy⟩ := WittVector.mem_frobeniusKerCoeffZeroIdeal_iff.mp
    (htop.symm ▸ Submodule.mem_top : (1 : SemiperfectTruncated p) ∈ _)
  have hpow : (y.1.coeff 0) ^ p = 0 := by
    rw [← WittVector.coeff_frobenius_charP, WittVector.mem_frobeniusKer_iff.mp y.2,
      WittVector.zero_coeff]
  have h1 : (1 : ZMod p) ^ p = 0 := by
    have := congrArg (evalZero p) hpow; rwa [hy, map_pow, map_one, map_zero] at this
  rw [one_pow] at h1; exact one_ne_zero h1
end SemiperfectTruncated
end SemiperfectWitness

section Witnesses
variable (p : ℕ) [hp : Fact p.Prime]

/-- Domain-authentic `[Nontrivial]` witness over `ZMod p` for `ofWitt`, `deRhamReesPrincipal`,
`ofPrincipalCartierWitt`, and `pushoutVOne`. -/
theorem exists_admissible_and_filtered_cw_witnesses_zmod :
    Nontrivial (ZMod p) ∧
      Function.Surjective (AdmissibleWittModule.ofWitt p (ZMod p)
        (WittVector.frobenius_surjective_of_perfect p (ZMod p))).proj ∧
      (∃ F : FilteredCartierWittDivisor p (ZMod p), F.IsUnitRees ∧ ¬ F.IsZeroRees) ∧
      (∃ F : FilteredCartierWittDivisor p (ZMod p), F.IsZeroRees ∧ ¬ F.IsUnitRees) := by
  have hnt : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.out.ne_one
  let hp0 : IsNilpotent (p : ZMod p) := ⟨1, by simp⟩
  let hF := WittVector.frobenius_surjective_of_perfect p (ZMod p)
  refine ⟨hnt, (AdmissibleWittModule.ofWitt p (ZMod p) hF).proj_surjective,
    ⟨FilteredCartierWittDivisor.deRhamReesPrincipal (p := p) hp0 1,
      (FilteredCartierWittDivisor.isUnitRees_deRhamReesPrincipal_iff hp0 1).mpr isUnit_one,
      by rw [FilteredCartierWittDivisor.isZeroRees_deRhamReesPrincipal_iff]; exact one_ne_zero⟩,
    ⟨FilteredCartierWittDivisor.deRhamReesPrincipal (p := p) hp0 0,
      (FilteredCartierWittDivisor.isZeroRees_deRhamReesPrincipal_iff hp0 0).mpr rfl,
      by rw [FilteredCartierWittDivisor.isUnitRees_deRhamReesPrincipal_iff]
         exact not_isUnit_zero⟩⟩

/-- Domain-authentic `[Nontrivial]` witness over `ZMod p` for `ofPrincipalCartierWitt` at
`ξ = p`. -/
theorem exists_ofPrincipalCartierWitt_zmod :
    Nontrivial (ZMod p) ∧
      (FilteredCartierWittDivisor.ofPrincipalCartierWitt (p := p) (R := ZMod p)
        (WittVector.frobenius_surjective_of_perfect p (ZMod p))
        (p : WittVector p (ZMod p)) ⟨1, by simp⟩ WittVector.isDistinguished_p).IsUnitRees :=
  ⟨ZMod.nontrivial_iff.mpr hp.out.ne_one,
    FilteredCartierWittDivisor.isUnitRees_ofPrincipalCartierWitt _ _ _ _⟩

/-- Domain-authentic `[Nontrivial]` witness over `ZMod p` for `pushoutVOne` at `uSharp = 0`. -/
theorem exists_pushoutVOne_zmod :
    Nontrivial (ZMod p) ∧
      (FilteredCartierWittDivisor.pushoutVOne (p := p) (R := ZMod p)
        ⟨1, by simp⟩ (WittVector.frobenius_surjective_of_perfect p (ZMod p))
        (0 : WittVector.frobeniusKer p (ZMod p) →ₗ[WittVector p (ZMod p)]
          WittVector p (ZMod p))).IsZeroRees :=
  ⟨ZMod.nontrivial_iff.mpr hp.out.ne_one, FilteredCartierWittDivisor.isZeroRees_pushoutVOne _ _ _⟩

/-- Domain-authentic `[Nontrivial]` semiperfect witness over `SemiperfectTruncated p`. -/
theorem exists_semiperfect_admissible_and_pushout_witness :
    let R := SemiperfectTruncated p
    let hF := SemiperfectTruncated.wittFrobenius_surjective p
    let hpN : IsNilpotent (p : R) := ⟨1, by simp⟩
    let uId : WittVector.frobeniusKer p R →ₗ[WittVector p R] WittVector.frobeniusKer p R :=
      LinearMap.id
    Nontrivial R ∧ Nontrivial (WittVector.frobeniusKer p R) ∧
      WittVector.frobeniusKerCoeffZeroIdeal p R ≠ ⊥ ∧
      WittVector.frobeniusKerCoeffZeroIdeal p R ≠ ⊤ ∧
      Function.Surjective (AdmissibleWittModule.ofWitt p R hF).proj ∧
      Nonempty ((AdmissibleWittModule.pushout hF R uId).carrier ≃ₗ[WittVector p R]
        WittVector p R) ∧
      ((FilteredCartierWittDivisor.pushoutVOne hpN hF uId).IsZeroRees ∧
        ¬ (FilteredCartierWittDivisor.pushoutVOne hpN hF uId).IsUnitRees) := by
  let R := SemiperfectTruncated p
  let hF := SemiperfectTruncated.wittFrobenius_surjective p
  let hpN : IsNilpotent (p : R) := ⟨1, by simp⟩
  let uId : WittVector.frobeniusKer p R →ₗ[WittVector p R] WittVector.frobeniusKer p R :=
    LinearMap.id
  refine ⟨inferInstance, inferInstance, fun hbot ↦ SemiperfectTruncated.rootElem_ne_zero p
      ((Submodule.mem_bot R).mp
        (hbot ▸ SemiperfectTruncated.rootElem_mem_frobeniusKerCoeffZeroIdeal p)),
    SemiperfectTruncated.frobeniusKerCoeffZeroIdeal_ne_top p,
    (AdmissibleWittModule.ofWitt p R hF).proj_surjective,
    ⟨AdmissibleWittModule.pushoutEquivWittOfBijective hF R Function.bijective_id⟩,
    FilteredCartierWittDivisor.isZeroRees_pushoutVOne hpN hF uId,
    FilteredCartierWittDivisor.not_isUnitRees_of_isZeroRees
      (FilteredCartierWittDivisor.isZeroRees_pushoutVOne hpN hF uId)⟩
end Witnesses
end AlgebraicGeometry
