module

public import PaperLib.RingTheory.FrobeniusSplitting.BracketPower
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Hilbert–Kunz Multiplicity, Frobenius Splitting Ideals, and $F$-Signature

General commutative-algebraic foundations of **Hilbert–Kunz multiplicity** (Monsky 1983,
Huneke 2013), **Frobenius splitting ideals** (Yao 2005, Aberbach–Enescu 2005, Tucker 2012), and
**$F$-signature** (Huneke–Leuschke 2002) over arbitrary commutative rings, reusing
`Ideal.bracketPow` from `PaperLib.RingTheory.FrobeniusSplitting.BracketPower`.

## Main definitions

* `PaperLib.Ideal.hilbertKunzRatio`: the `e`-th Hilbert–Kunz ratio of an ideal `I` at base `p`
  and dimension `d`.
* `PaperLib.Ideal.HasHilbertKunzMultiplicity`: predicate asserting finite colengths and limit
  convergence of `PaperLib.Ideal.hilbertKunzRatio`.
* `PaperLib.Ideal.hilbertKunzMultiplicity`: canonical real-valued Hilbert–Kunz multiplicity.
* `PaperLib.Ideal.frobeniusSplittingIdeal`: the `e`-th Frobenius splitting ideal `I_e(I)`.
* `PaperLib.Ring.fSignatureRatio`, `PaperLib.Ring.HasFSignature`, `PaperLib.Ring.fSignature`:
  the `e`-th $F$-signature ratio, limit predicate, and real-valued $F$-signature.

## Main results

* `PaperLib.Ideal.length_quotient_map_equiv`, `PaperLib.Ideal.hilbertKunzRatio_map_equiv`,
  `PaperLib.Ideal.hasHilbertKunzMultiplicity_map_equiv_iff`,
  `PaperLib.Ideal.hilbertKunzMultiplicity_map_equiv`,
  `PaperLib.Ideal.map_frobeniusSplittingIdeal_equiv`, `PaperLib.Ring.fSignatureRatio_map_equiv`,
  `PaperLib.Ring.hasFSignature_map_equiv_iff`, `PaperLib.Ring.fSignature_map_equiv`:
  ring-isomorphism invariance of quotient lengths, Hilbert–Kunz invariants, Frobenius splitting
  ideals, and $F$-signature.
* `PaperLib.Ideal.bracketPow_le_frobeniusSplittingIdeal`,
  `PaperLib.Ring.fSignatureRatio_le_hilbertKunzRatio`,
  `PaperLib.Ring.fSignature_le_hilbertKunzMultiplicity`: fundamental inclusion `I^[p^e] ≤ I_e(I)`
  and inequality `s(R) ≤ e_HK(I; R)`.
* `PaperLib.Module.length_eq_length_of_pow_ker_annihilate`,
  `PaperLib.Ideal.length_quotient_eq_finrank_of_pow_ker_le`: length equals residue-field `finrank`
  bridge for augmented `k`-algebras.
* `PaperLib.Field.exists_addMonoidHom_frobenius_apply_one`: existence of `p ^ (-e)`-linear
  functionals over arbitrary (possibly imperfect) fields of exponential characteristic `p`.
* `PaperLib.Polynomial.hasHilbertKunzMultiplicity_span_X_pow`,
  `PaperLib.Polynomial.frobeniusSplittingIdeal_span_X`, `PaperLib.Polynomial.hasFSignature_span_X`,
  `PaperLib.Polynomial.not_hasHilbertKunzMultiplicity_bot`,
  `PaperLib.Polynomial.not_hasFSignature_bot`,
  `PaperLib.Polynomial.fSignature_lt_hilbertKunzMultiplicity_dualNumbers`: nontrivial positive,
  negative, and strict-separation witnesses on `k[X]` and `k[X] ⧸ (X ^ 2)`.

## References

* P. Monsky, *The Hilbert–Kunz function*, Math. Ann. 263 (1983), 43–49.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Univ. Press, 1998.
* C. Huneke and G. J. Leuschke, *Two theorems about maximal Cohen–Macaulay modules*,
  Math. Ann. 324 (2002), 391–404.
* I. M. Aberbach and F. Enescu, *The structure of F-pure rings*, Math. Z. 250 (2005), 791–806.
* Y. Yao, *Observations on the F-signature of local rings of characteristic p*,
  J. Algebra 299 (2006), 198–218.
* K. Tucker, *F-signature exists*, Invent. Math. 190 (2012), 743–765.
* C. Huneke, *Hilbert–Kunz multiplicity and the F-signature*, in *Commutative Algebra*,
  Springer (2013), 485–525.
-/

public section

open Filter Topology

namespace PaperLib

/-! ### Quotient length helpers -/

namespace Ideal

section LengthHelpers

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma comp_symm_toRingHom (f : R ≃+* S) :
    (f.symm : S →+* R).comp (f : R →+* S) = RingHom.id R :=
  RingHom.ext fun x ↦ f.symm_apply_apply x

private def orderIsoMapEquiv (f : R ≃+* S) : Ideal R ≃o Ideal S where
  toFun I := I.map (f : R →+* S)
  invFun J := J.map (f.symm : S →+* R)
  left_inv I := by dsimp only; rw [Ideal.map_map, comp_symm_toRingHom, Ideal.map_id]
  right_inv J := by
    dsimp only
    rw [Ideal.map_map, show (f : R →+* S).comp (f.symm : S →+* R) = RingHom.id S from
      RingHom.ext fun y ↦ f.apply_symm_apply y, Ideal.map_id]
  map_rel_iff' {I J} := by
    refine ⟨fun h ↦ ?_, fun h ↦ Ideal.map_mono h⟩
    change I.map (f : R →+* S) ≤ J.map (f : R →+* S) at h
    have h' := Ideal.map_mono (f := (f.symm : S →+* R)) h
    rwa [Ideal.map_map, Ideal.map_map, comp_symm_toRingHom, Ideal.map_id, Ideal.map_id] at h'

/-- Extending an ideal along `f : R ≃+* S` preserves `Module.length R (R ⧸ I)`. -/
theorem length_quotient_map_equiv (f : R ≃+* S) (I : Ideal R) :
    Module.length S (S ⧸ I.map (f : R →+* S)) = Module.length R (R ⧸ I) := by
  rw [Module.length_quotient, Module.length_quotient]
  apply WithBot.coe_injective
  rw [Order.coheight_eq_krullDim_Ici, Order.coheight_eq_krullDim_Ici]
  let g := orderIsoMapEquiv f
  let e : Set.Ici I ≃o Set.Ici (g I) :=
    { toFun := fun ⟨J, hJ⟩ ↦ ⟨g J, g.monotone hJ⟩
      invFun := fun ⟨K, hK⟩ ↦ ⟨g.symm K, Set.mem_Ici.mpr <| by
        simpa only [OrderIso.symm_apply_apply] using g.symm.monotone hK⟩
      left_inv := fun ⟨J, _⟩ ↦ Subtype.ext (g.symm_apply_apply J)
      right_inv := fun ⟨K, _⟩ ↦ Subtype.ext (g.apply_symm_apply K)
      map_rel_iff' := fun {a b} ↦ g.map_rel_iff }
  exact (Order.krullDim_eq_of_orderIso e).symm

private theorem length_quotient_top : Module.length R (R ⧸ (⊤ : Ideal R)) = 0 := by
  have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.length_eq_zero

private theorem length_quotient_toNat_anti {I J : Ideal R} (h : I ≤ J)
    (hI : Module.length R (R ⧸ I) ≠ ⊤) :
    (Module.length R (R ⧸ J)).toNat ≤ (Module.length R (R ⧸ I)).toNat :=
  ENat.toNat_le_toNat
    (Module.length_le_of_surjective (Submodule.factor h) (Submodule.factor_surjective h)) hI

end LengthHelpers

/-! ### Hilbert–Kunz multiplicity -/

section HilbertKunz

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The `e`-th **Hilbert–Kunz ratio** of `I : Ideal R` at base `p` and dimension `d`:
`((Module.length R (R ⧸ I.bracketPow (p ^ e))).toNat : ℝ) / ((p ^ e : ℕ) : ℝ) ^ d`. -/
@[expose]
noncomputable def hilbertKunzRatio (I : Ideal R) (p d e : ℕ) : ℝ :=
  ((Module.length R (R ⧸ I.bracketPow (p ^ e))).toNat : ℝ) / ((p ^ e : ℕ) : ℝ) ^ d

/-- Definitional expansion of `PaperLib.Ideal.hilbertKunzRatio`. -/
theorem hilbertKunzRatio_def (I : Ideal R) (p d e : ℕ) :
    hilbertKunzRatio I p d e =
      ((Module.length R (R ⧸ I.bracketPow (p ^ e))).toNat : ℝ) / ((p ^ e : ℕ) : ℝ) ^ d := rfl

/-- Every Hilbert–Kunz ratio is nonnegative. -/
theorem hilbertKunzRatio_nonneg (I : Ideal R) (p d e : ℕ) : 0 ≤ hilbertKunzRatio I p d e := by
  rw [hilbertKunzRatio_def]; positivity

@[simp, grind =]
theorem hilbertKunzRatio_zero_exp (I : Ideal R) (p d : ℕ) :
    hilbertKunzRatio I p d 0 = ((Module.length R (R ⧸ I)).toNat : ℝ) := by
  rw [hilbertKunzRatio_def, pow_zero, Ideal.bracketPow_one, Nat.cast_one, one_pow, div_one]

@[simp, grind =]
theorem hilbertKunzRatio_top (p d e : ℕ) : hilbertKunzRatio (⊤ : Ideal R) p d e = 0 := by
  rw [hilbertKunzRatio_def, Ideal.top_bracketPow, length_quotient_top, ENat.toNat_zero,
    Nat.cast_zero, zero_div]

/-- Antitonicity of `hilbertKunzRatio` in `I` under finite length at exponent `e`. -/
theorem hilbertKunzRatio_anti {I J : Ideal R} (h : I ≤ J) {p d e : ℕ}
    (hfin : Module.length R (R ⧸ I.bracketPow (p ^ e)) ≠ ⊤) :
    hilbertKunzRatio J p d e ≤ hilbertKunzRatio I p d e := by
  rw [hilbertKunzRatio_def, hilbertKunzRatio_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast length_quotient_toNat_anti (Ideal.bracketPow_mono h (p ^ e)) hfin

/-- Hilbert–Kunz ratios are invariant under ring isomorphisms `f : R ≃+* S`. -/
theorem hilbertKunzRatio_map_equiv (p d e : ℕ) (f : R ≃+* S) (I : Ideal R) :
    hilbertKunzRatio (I.map (f : R →+* S)) p d e = hilbertKunzRatio I p d e := by
  rw [hilbertKunzRatio_def, hilbertKunzRatio_def,
    ← Ideal.map_bracketPow_of_surjective f.surjective I (p ^ e),
    length_quotient_map_equiv f (I.bracketPow (p ^ e))]

/-- Predicate asserting that `I` has **Hilbert–Kunz multiplicity** `c : ℝ` at base `p` and
dimension `d`: every `R ⧸ I.bracketPow (p ^ e)` has finite length (guarding `ENat.toNat`), and
`hilbertKunzRatio I p d` tends to `c` as `e → ∞`. -/
@[expose]
def HasHilbertKunzMultiplicity (I : Ideal R) (p d : ℕ) (c : ℝ) : Prop :=
  (∀ e : ℕ, Module.length R (R ⧸ I.bracketPow (p ^ e)) ≠ ⊤) ∧
    Tendsto (hilbertKunzRatio I p d) atTop (𝓝 c)

theorem hasHilbertKunzMultiplicity_iff (I : Ideal R) (p d : ℕ) (c : ℝ) :
    HasHilbertKunzMultiplicity I p d c ↔
      (∀ e : ℕ, Module.length R (R ⧸ I.bracketPow (p ^ e)) ≠ ⊤) ∧
        Tendsto (hilbertKunzRatio I p d) atTop (𝓝 c) := Iff.rfl

/-- The **Hilbert–Kunz multiplicity** of `I` at base `p` and dimension `d`, defined as
`limUnder atTop (hilbertKunzRatio I p d)`. -/
@[expose]
noncomputable def hilbertKunzMultiplicity (I : Ideal R) (p d : ℕ) : ℝ :=
  limUnder atTop (hilbertKunzRatio I p d)

/-- Definitional expansion of `PaperLib.Ideal.hilbertKunzMultiplicity`. -/
theorem hilbertKunzMultiplicity_def (I : Ideal R) (p d : ℕ) :
    hilbertKunzMultiplicity I p d = limUnder atTop (hilbertKunzRatio I p d) := rfl

/-- Finite length at exponent `e` from `HasHilbertKunzMultiplicity`. -/
theorem HasHilbertKunzMultiplicity.length_ne_top {I : Ideal R} {p d : ℕ} {c : ℝ}
    (h : HasHilbertKunzMultiplicity I p d c) (e : ℕ) :
    Module.length R (R ⧸ I.bracketPow (p ^ e)) ≠ ⊤ := h.1 e

/-- Ratio convergence from `HasHilbertKunzMultiplicity`. -/
theorem HasHilbertKunzMultiplicity.tendsto {I : Ideal R} {p d : ℕ} {c : ℝ}
    (h : HasHilbertKunzMultiplicity I p d c) :
    Tendsto (hilbertKunzRatio I p d) atTop (𝓝 c) := h.2

/-- Uniqueness of the Hilbert–Kunz multiplicity limit. -/
theorem HasHilbertKunzMultiplicity.unique {I : Ideal R} {p d : ℕ} {c₁ c₂ : ℝ}
    (h₁ : HasHilbertKunzMultiplicity I p d c₁) (h₂ : HasHilbertKunzMultiplicity I p d c₂) :
    c₁ = c₂ := tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- When `HasHilbertKunzMultiplicity I p d c`, `hilbertKunzMultiplicity I p d = c`. -/
theorem HasHilbertKunzMultiplicity.hilbertKunzMultiplicity_eq {I : Ideal R} {p d : ℕ} {c : ℝ}
    (h : HasHilbertKunzMultiplicity I p d c) : hilbertKunzMultiplicity I p d = c :=
  h.tendsto.limUnder_eq

/-- Every Hilbert–Kunz multiplicity limit is nonnegative. -/
theorem HasHilbertKunzMultiplicity.nonneg {I : Ideal R} {p d : ℕ} {c : ℝ}
    (h : HasHilbertKunzMultiplicity I p d c) : 0 ≤ c :=
  ge_of_tendsto' h.tendsto fun e ↦ hilbertKunzRatio_nonneg I p d e

/-- Monotonicity of Hilbert–Kunz multiplicity: `I ≤ J` implies `cJ ≤ cI`. -/
theorem HasHilbertKunzMultiplicity.anti {I J : Ideal R} (hIJ : I ≤ J) {p d : ℕ} {cI cJ : ℝ}
    (hI : HasHilbertKunzMultiplicity I p d cI) (hJ : HasHilbertKunzMultiplicity J p d cJ) :
    cJ ≤ cI :=
  le_of_tendsto_of_tendsto' hJ.tendsto hI.tendsto fun e ↦
    hilbertKunzRatio_anti hIJ (hI.length_ne_top e)

/-- `HasHilbertKunzMultiplicity` is invariant under ring isomorphisms `f : R ≃+* S`. -/
theorem hasHilbertKunzMultiplicity_map_equiv_iff (p d : ℕ) (f : R ≃+* S) {I : Ideal R} {c : ℝ} :
    HasHilbertKunzMultiplicity (I.map (f : R →+* S)) p d c ↔
      HasHilbertKunzMultiplicity I p d c := by
  have hlen : ∀ e, Module.length S (S ⧸ (I.map (f : R →+* S)).bracketPow (p ^ e)) =
      Module.length R (R ⧸ I.bracketPow (p ^ e)) := fun e ↦ by
    rw [← Ideal.map_bracketPow_of_surjective f.surjective I (p ^ e), length_quotient_map_equiv]
  simp only [hasHilbertKunzMultiplicity_iff, hlen,
    show hilbertKunzRatio (I.map (f : R →+* S)) p d = hilbertKunzRatio I p d from
      funext fun e ↦ hilbertKunzRatio_map_equiv p d e f I]

/-- `PaperLib.Ideal.hilbertKunzMultiplicity` is invariant under ring isomorphisms `f : R ≃+* S`. -/
theorem hilbertKunzMultiplicity_map_equiv (p d : ℕ) (f : R ≃+* S) (I : Ideal R) :
    hilbertKunzMultiplicity (I.map (f : R →+* S)) p d = hilbertKunzMultiplicity I p d := by
  rw [hilbertKunzMultiplicity_def, hilbertKunzMultiplicity_def,
    show hilbertKunzRatio (I.map (f : R →+* S)) p d = hilbertKunzRatio I p d from
      funext fun e ↦ hilbertKunzRatio_map_equiv p d e f I]

end HilbertKunz

/-! ### Frobenius splitting ideal -/

section FrobeniusSplittingIdeal

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The **`e`-th Frobenius splitting ideal** `frobeniusSplittingIdeal I p e` (Yao / Aberbach–Enescu
/ Tucker) of an ideal `I` of a commutative semiring `R`: all `x : R` with `φ x ∈ I` for every
`φ : R →+ R` satisfying `φ (a ^ (p ^ e) * y) = a * φ y` for all `a, y : R`. -/
@[expose]
def frobeniusSplittingIdeal (I : Ideal R) (p e : ℕ) : Ideal R where
  carrier := {x : R | ∀ φ : R →+ R, (∀ a y : R, φ (a ^ (p ^ e) * y) = a * φ y) → φ x ∈ I}
  add_mem' {x y} hx hy φ hφ := by rw [map_add]; exact I.add_mem (hx φ hφ) (hy φ hφ)
  zero_mem' φ _ := by rw [map_zero]; exact I.zero_mem
  smul_mem' r {x} hx φ hφ := by
    let ψ : R →+ R :=
      { toFun := fun y ↦ φ (r * y), map_zero' := by rw [mul_zero, map_zero]
        map_add' := fun y₁ y₂ ↦ by rw [mul_add, map_add] }
    exact hx ψ fun a y ↦ by
      change φ (r * (a ^ (p ^ e) * y)) = a * φ (r * y); rw [mul_left_comm, hφ]

/-- Definitional carrier expansion of `PaperLib.Ideal.frobeniusSplittingIdeal`. -/
theorem frobeniusSplittingIdeal_def (I : Ideal R) (p e : ℕ) :
    (frobeniusSplittingIdeal I p e : Set R) =
      {x : R | ∀ φ : R →+ R, (∀ a y : R, φ (a ^ (p ^ e) * y) = a * φ y) → φ x ∈ I} := rfl

@[grind =]
theorem mem_frobeniusSplittingIdeal_iff (I : Ideal R) (p e : ℕ) (x : R) :
    x ∈ frobeniusSplittingIdeal I p e ↔
      ∀ φ : R →+ R, (∀ a y : R, φ (a ^ (p ^ e) * y) = a * φ y) → φ x ∈ I := Iff.rfl

@[simp, grind =]
theorem frobeniusSplittingIdeal_zero_exp (I : Ideal R) (p : ℕ) :
    frobeniusSplittingIdeal I p 0 = I := by
  ext x; rw [mem_frobeniusSplittingIdeal_iff]
  refine ⟨fun hx ↦ hx (AddMonoidHom.id R) fun a y ↦ by simp, fun hx φ hφ ↦ ?_⟩
  have h1 : φ x = x * φ 1 := by simpa only [pow_zero, pow_one, mul_one] using hφ x 1
  rw [h1]; exact I.mul_mem_right (φ 1) hx

@[simp, grind =]
theorem frobeniusSplittingIdeal_top (p e : ℕ) :
    frobeniusSplittingIdeal (⊤ : Ideal R) p e = ⊤ := by
  ext x; simp [mem_frobeniusSplittingIdeal_iff]

/-- `frobeniusSplittingIdeal I p e = ⊤` iff every `p ^ e`-linear `φ : R →+ R` sends `1` to `I`. -/
theorem frobeniusSplittingIdeal_eq_top_iff (I : Ideal R) (p e : ℕ) :
    frobeniusSplittingIdeal I p e = ⊤ ↔
      ∀ φ : R →+ R, (∀ a y : R, φ (a ^ (p ^ e) * y) = a * φ y) → φ 1 ∈ I := by
  rw [Ideal.eq_top_iff_one, mem_frobeniusSplittingIdeal_iff]

/-- Every bracket power `I.bracketPow (p ^ e)` is contained in `frobeniusSplittingIdeal I p e`. -/
theorem bracketPow_le_frobeniusSplittingIdeal (I : Ideal R) (p e : ℕ) :
    I.bracketPow (p ^ e) ≤ frobeniusSplittingIdeal I p e := by
  rw [Ideal.bracketPow_def, Ideal.span_le]
  rintro _ ⟨a, ha, rfl⟩ φ hφ
  have h1 : φ (a ^ (p ^ e)) = a * φ 1 := by simpa only [mul_one] using hφ a 1
  rw [h1]; exact I.mul_mem_right (φ 1) ha

/-- The Frobenius splitting ideal is monotone in `I`. -/
theorem frobeniusSplittingIdeal_mono {I J : Ideal R} (h : I ≤ J) (p e : ℕ) :
    frobeniusSplittingIdeal I p e ≤ frobeniusSplittingIdeal J p e :=
  fun _ hx φ hφ ↦ h (hx φ hφ)

/-- Frobenius splitting ideals commute with binary intersections. -/
theorem frobeniusSplittingIdeal_inf (I J : Ideal R) (p e : ℕ) :
    frobeniusSplittingIdeal (I ⊓ J) p e =
      frobeniusSplittingIdeal I p e ⊓ frobeniusSplittingIdeal J p e := by
  ext x; simp only [mem_frobeniusSplittingIdeal_iff, Ideal.mem_inf]
  exact ⟨fun h ↦ ⟨fun φ hφ ↦ (h φ hφ).1, fun φ hφ ↦ (h φ hφ).2⟩,
    fun ⟨h₁, h₂⟩ φ hφ ↦ ⟨h₁ φ hφ, h₂ φ hφ⟩⟩

private def conjAddHom (f : R ≃+* S) (ψ : S →+ S) : R →+ R :=
  f.symm.toAddEquiv.toAddMonoidHom.comp (ψ.comp f.toAddEquiv.toAddMonoidHom)

private theorem conjAddHom_linear (f : R ≃+* S) {p e : ℕ} {ψ : S →+ S}
    (hψ : ∀ b z : S, ψ (b ^ (p ^ e) * z) = b * ψ z) (a z : R) :
    conjAddHom f ψ (a ^ (p ^ e) * z) = a * conjAddHom f ψ z := by
  change f.symm (ψ (f (a ^ (p ^ e) * z))) = a * f.symm (ψ (f z))
  rw [map_mul, map_pow, hψ, map_mul, f.symm_apply_apply]

/-- Ring isomorphisms commute with `PaperLib.Ideal.frobeniusSplittingIdeal`. -/
theorem map_frobeniusSplittingIdeal_equiv (f : R ≃+* S) (I : Ideal R) (p e : ℕ) :
    (frobeniusSplittingIdeal I p e).map (f : R →+* S) =
      frobeniusSplittingIdeal (I.map (f : R →+* S)) p e := by
  ext y
  rw [Ideal.mem_map_iff_of_surjective (f : R →+* S) f.surjective, mem_frobeniusSplittingIdeal_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩ ψ hψ
    change ψ (f x) ∈ I.map (f : R →+* S)
    rw [← f.apply_symm_apply (ψ (f x))]
    exact Ideal.mem_map_of_mem (f : R →+* S) (hx (conjAddHom f ψ) (conjAddHom_linear f hψ))
  · intro hy
    refine ⟨f.symm y, fun φ hφ ↦ ?_, f.apply_symm_apply y⟩
    obtain ⟨u, hu, huf⟩ := (Ideal.mem_map_iff_of_surjective (f : R →+* S) f.surjective).mp
      (hy (conjAddHom f.symm φ) (conjAddHom_linear f.symm hφ))
    change f u = f (φ (f.symm y)) at huf
    rwa [← f.injective huf]

end FrobeniusSplittingIdeal

end Ideal

/-! ### $F$-signature -/

namespace Ring

section FSignature

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The `e`-th **$F$-signature ratio** of `I : Ideal R` at base `p` and dimension `d`:
`((Module.length R (R ⧸ Ideal.frobeniusSplittingIdeal I p e)).toNat : ℝ) /`
`((p ^ e : ℕ) : ℝ) ^ d`. -/
@[expose]
noncomputable def fSignatureRatio (p d e : ℕ) (I : Ideal R) : ℝ :=
  ((Module.length R (R ⧸ Ideal.frobeniusSplittingIdeal I p e)).toNat : ℝ) /
    ((p ^ e : ℕ) : ℝ) ^ d

/-- Definitional expansion of `PaperLib.Ring.fSignatureRatio`. -/
theorem fSignatureRatio_def (p d e : ℕ) (I : Ideal R) :
    fSignatureRatio p d e I =
      ((Module.length R (R ⧸ Ideal.frobeniusSplittingIdeal I p e)).toNat : ℝ) /
        ((p ^ e : ℕ) : ℝ) ^ d := rfl

/-- Every $F$-signature ratio is nonnegative. -/
theorem fSignatureRatio_nonneg (p d e : ℕ) (I : Ideal R) : 0 ≤ fSignatureRatio p d e I := by
  rw [fSignatureRatio_def]; positivity

@[simp, grind =]
theorem fSignatureRatio_zero_exp (p d : ℕ) (I : Ideal R) :
    fSignatureRatio p d 0 I = ((Module.length R (R ⧸ I)).toNat : ℝ) := by
  rw [fSignatureRatio_def, Ideal.frobeniusSplittingIdeal_zero_exp, pow_zero, Nat.cast_one, one_pow,
    div_one]

@[simp, grind =]
theorem fSignatureRatio_top (p d e : ℕ) : fSignatureRatio p d e (⊤ : Ideal R) = 0 := by
  rw [fSignatureRatio_def, Ideal.frobeniusSplittingIdeal_top, Ideal.length_quotient_top,
    ENat.toNat_zero, Nat.cast_zero, zero_div]

/-- Antitonicity of `fSignatureRatio` in `I` under finite length at exponent `e`. -/
theorem fSignatureRatio_anti {I J : Ideal R} (h : I ≤ J) {p d e : ℕ}
    (hfin : Module.length R (R ⧸ Ideal.frobeniusSplittingIdeal I p e) ≠ ⊤) :
    fSignatureRatio p d e J ≤ fSignatureRatio p d e I := by
  rw [fSignatureRatio_def, fSignatureRatio_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Ideal.length_quotient_toNat_anti (Ideal.frobeniusSplittingIdeal_mono h p e) hfin

/-- Comparison `fSignatureRatio p d e I ≤ Ideal.hilbertKunzRatio I p d e` under finite bracket-power
quotient length at exponent `e`. -/
theorem fSignatureRatio_le_hilbertKunzRatio (p d e : ℕ) {I : Ideal R}
    (hfin : Module.length R (R ⧸ I.bracketPow (p ^ e)) ≠ ⊤) :
    fSignatureRatio p d e I ≤ Ideal.hilbertKunzRatio I p d e := by
  rw [fSignatureRatio_def, Ideal.hilbertKunzRatio_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Ideal.length_quotient_toNat_anti
    (Ideal.bracketPow_le_frobeniusSplittingIdeal I p e) hfin

/-- $F$-signature ratios are invariant under ring isomorphisms `f : R ≃+* S`. -/
theorem fSignatureRatio_map_equiv (p d e : ℕ) (f : R ≃+* S) (I : Ideal R) :
    fSignatureRatio p d e (I.map (f : R →+* S)) = fSignatureRatio p d e I := by
  rw [fSignatureRatio_def, fSignatureRatio_def,
    ← Ideal.map_frobeniusSplittingIdeal_equiv f I p e,
    Ideal.length_quotient_map_equiv f (Ideal.frobeniusSplittingIdeal I p e)]

/-- Predicate asserting that `I` has **$F$-signature** `c : ℝ` at base `p` and dimension `d`:
every `R ⧸ Ideal.frobeniusSplittingIdeal I p e` has finite length (guarding `ENat.toNat`), and
`fSignatureRatio p d e I → c` as `e → ∞`. -/
@[expose]
def HasFSignature (p d : ℕ) (I : Ideal R) (c : ℝ) : Prop :=
  (∀ e : ℕ, Module.length R (R ⧸ Ideal.frobeniusSplittingIdeal I p e) ≠ ⊤) ∧
    Tendsto (fun e ↦ fSignatureRatio p d e I) atTop (𝓝 c)

theorem hasFSignature_iff (p d : ℕ) (I : Ideal R) (c : ℝ) :
    HasFSignature p d I c ↔
      (∀ e : ℕ, Module.length R (R ⧸ Ideal.frobeniusSplittingIdeal I p e) ≠ ⊤) ∧
        Tendsto (fun e ↦ fSignatureRatio p d e I) atTop (𝓝 c) := Iff.rfl

/-- The **$F$-signature** of `I` at base `p` and dimension `d`, defined as
`limUnder atTop (fun e ↦ fSignatureRatio p d e I)`. -/
@[expose]
noncomputable def fSignature (p d : ℕ) (I : Ideal R) : ℝ :=
  limUnder atTop (fun e ↦ fSignatureRatio p d e I)

/-- Definitional expansion of `PaperLib.Ring.fSignature`. -/
theorem fSignature_def (p d : ℕ) (I : Ideal R) :
    fSignature p d I = limUnder atTop (fun e ↦ fSignatureRatio p d e I) := rfl

/-- Finite length at exponent `e` from `HasFSignature`. -/
theorem HasFSignature.length_ne_top {p d : ℕ} {I : Ideal R} {c : ℝ}
    (h : HasFSignature p d I c) (e : ℕ) :
    Module.length R (R ⧸ Ideal.frobeniusSplittingIdeal I p e) ≠ ⊤ := h.1 e

/-- Ratio convergence from `HasFSignature`. -/
theorem HasFSignature.tendsto {p d : ℕ} {I : Ideal R} {c : ℝ} (h : HasFSignature p d I c) :
    Tendsto (fun e ↦ fSignatureRatio p d e I) atTop (𝓝 c) := h.2

/-- Uniqueness of the $F$-signature limit. -/
theorem HasFSignature.unique {p d : ℕ} {I : Ideal R} {c₁ c₂ : ℝ}
    (h₁ : HasFSignature p d I c₁) (h₂ : HasFSignature p d I c₂) : c₁ = c₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- When `HasFSignature p d I c`, `fSignature p d I = c`. -/
theorem HasFSignature.fSignature_eq {p d : ℕ} {I : Ideal R} {c : ℝ}
    (h : HasFSignature p d I c) : fSignature p d I = c := h.tendsto.limUnder_eq

/-- Every $F$-signature limit is nonnegative. -/
theorem HasFSignature.nonneg {p d : ℕ} {I : Ideal R} {c : ℝ} (h : HasFSignature p d I c) :
    0 ≤ c := ge_of_tendsto' h.tendsto fun e ↦ fSignatureRatio_nonneg p d e I

/-- Monotonicity of $F$-signature: `I ≤ J` implies `cJ ≤ cI`. -/
theorem HasFSignature.anti {I J : Ideal R} (hIJ : I ≤ J) {p d : ℕ} {cI cJ : ℝ}
    (hI : HasFSignature p d I cI) (hJ : HasFSignature p d J cJ) : cJ ≤ cI :=
  le_of_tendsto_of_tendsto' hJ.tendsto hI.tendsto fun e ↦
    fSignatureRatio_anti hIJ (hI.length_ne_top e)

/-- Fundamental comparison: whenever both limits exist for `I`, `c_f ≤ c_hk`. -/
theorem fSignature_le_hilbertKunzMultiplicity {p d : ℕ} {I : Ideal R} {c_hk c_f : ℝ}
    (h_hk : Ideal.HasHilbertKunzMultiplicity I p d c_hk) (h_f : HasFSignature p d I c_f) :
    c_f ≤ c_hk :=
  le_of_tendsto_of_tendsto' h_f.tendsto h_hk.tendsto fun e ↦
    fSignatureRatio_le_hilbertKunzRatio p d e (h_hk.length_ne_top e)

/-- `PaperLib.Ring.HasFSignature` is invariant under ring isomorphisms `f : R ≃+* S`. -/
theorem hasFSignature_map_equiv_iff (p d : ℕ) (f : R ≃+* S) {I : Ideal R} {c : ℝ} :
    HasFSignature p d (I.map (f : R →+* S)) c ↔ HasFSignature p d I c := by
  have hlen : ∀ e, Module.length S (S ⧸ Ideal.frobeniusSplittingIdeal (I.map (f : R →+* S)) p e) =
      Module.length R (R ⧸ Ideal.frobeniusSplittingIdeal I p e) := fun e ↦ by
    rw [← Ideal.map_frobeniusSplittingIdeal_equiv f I p e, Ideal.length_quotient_map_equiv]
  simp only [hasFSignature_iff, hlen,
    show (fun e ↦ fSignatureRatio p d e (I.map (f : R →+* S))) =
      (fun e ↦ fSignatureRatio p d e I) from funext fun e ↦ fSignatureRatio_map_equiv p d e f I]

/-- `PaperLib.Ring.fSignature` is invariant under ring isomorphisms `f : R ≃+* S`. -/
theorem fSignature_map_equiv (p d : ℕ) (f : R ≃+* S) (I : Ideal R) :
    fSignature p d (I.map (f : R →+* S)) = fSignature p d I := by
  rw [fSignature_def, fSignature_def,
    show (fun e ↦ fSignatureRatio p d e (I.map (f : R →+* S))) =
      (fun e ↦ fSignatureRatio p d e I) from funext fun e ↦ fSignatureRatio_map_equiv p d e f I]

end FSignature

end Ring

/-! ### Finite-length = `finrank` bridge for augmented `k`-algebras -/

section LengthFinrankBridge

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

private theorem length_eq_length_of_ker_annihilate (π : R →ₐ[k] k) {M : Type*}
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    (hker : ∀ r ∈ RingHom.ker π.toRingHom, ∀ m : M, r • m = 0) :
    Module.length R M = Module.length k M := by
  have hsmul : ∀ (r : R) (m : M), r • m = (π r) • m := fun r m ↦ by
    have h0 := hker (r - algebraMap k R (π r)) (by simp [RingHom.mem_ker]) m
    rw [sub_smul, sub_eq_zero, algebraMap_smul] at h0; exact h0
  let e : Submodule R M ≃o Submodule k M :=
    { toFun := Submodule.restrictScalars k
      invFun := fun V ↦
        { V.toAddSubmonoid with
          smul_mem' := fun r {m} hm ↦ by
            change r • m ∈ V; rw [hsmul r m]; exact V.smul_mem (π r) hm }
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso e

namespace Module

/-- For an augmented `k`-algebra `π : R →ₐ[k] k` and any `R`-module `M` (with compatible
`k`-action) annihilated by some `(ker π) ^ N`, `Module.length R M = Module.length k M` in `ℕ∞`. -/
theorem length_eq_length_of_pow_ker_annihilate (π : R →ₐ[k] k) {M : Type*}
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    (hpow : ∃ N : ℕ, ∀ r ∈ (RingHom.ker π.toRingHom) ^ N, ∀ m : M, r • m = 0) :
    Module.length R M = Module.length k M := by
  obtain ⟨N, hN⟩ := hpow
  induction N generalizing M with
  | zero =>
    have : Subsingleton M := subsingleton_iff.mpr fun x y ↦ by
      have hx := hN 1 (by simp) x; have hy := hN 1 (by simp) y
      rw [one_smul] at hx hy; exact hx.trans hy.symm
    rw [Module.length_eq_zero, Module.length_eq_zero]
  | succ n ih =>
    let 𝔪 : Ideal R := RingHom.ker π.toRingHom
    let S : Submodule R M := 𝔪 • (⊤ : Submodule R M)
    have hS : ∀ r ∈ 𝔪 ^ n, ∀ s : S, r • s = 0 := fun r hr ⟨s, hs⟩ ↦ Subtype.ext <| by
      change r • s = 0
      refine Submodule.smul_induction_on hs ?_ fun x y hx hy ↦ by rw [smul_add, hx, hy, add_zero]
      intro a ha m _
      rw [smul_smul]; exact hN (r * a) (by rw [pow_succ]; exact Ideal.mul_mem_mul hr ha) m
    have hQ : ∀ r ∈ 𝔪, ∀ q : M ⧸ S, r • q = 0 := fun r hr q ↦ by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective S q
      exact (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.smul_mem_smul hr Submodule.mem_top)
    have hex : Function.Exact S.subtype S.mkQ :=
      LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ, Submodule.range_subtype])
    rw [Module.length_eq_add_of_exact S.subtype S.mkQ S.injective_subtype S.mkQ_surjective hex,
      ih hS, length_eq_length_of_ker_annihilate π hQ,
      ← Module.length_eq_add_of_exact (S.subtype.restrictScalars k) (S.mkQ.restrictScalars k)
        S.injective_subtype S.mkQ_surjective hex]

end Module

namespace Ideal

/-- Under `π : R →ₐ[k] k` and `∃ N, (ker π) ^ N ≤ I`,
`Module.length R (R ⧸ I) = Module.length k (R ⧸ I)`. -/
theorem length_quotient_eq_length_of_pow_ker_le (π : R →ₐ[k] k) {I : Ideal R}
    (hpow : ∃ N : ℕ, (RingHom.ker π.toRingHom) ^ N ≤ I) :
    Module.length R (R ⧸ I) = Module.length k (R ⧸ I) := by
  obtain ⟨N, hN⟩ := hpow
  refine Module.length_eq_length_of_pow_ker_annihilate π ⟨N, fun r hr q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right x (hN hr))

/-- Under `∃ N, (ker π) ^ N ≤ I`, `R ⧸ I` has finite `R`-length iff it is `k`-finite. -/
theorem length_quotient_ne_top_iff_finite_of_pow_ker_le (π : R →ₐ[k] k) {I : Ideal R}
    (hpow : ∃ N : ℕ, (RingHom.ker π.toRingHom) ^ N ≤ I) :
    Module.length R (R ⧸ I) ≠ ⊤ ↔ Module.Finite k (R ⧸ I) := by
  rw [length_quotient_eq_length_of_pow_ker_le π hpow]
  refine ⟨fun h ↦ ?_, fun _ ↦ by
    rw [Module.length_eq_finrank k (R ⧸ I)]; exact ENat.natCast_ne_top _⟩
  rw [Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian] at h
  exact ⟨h.1.noetherian ⊤⟩

/-- **Finite-length = `finrank` bridge**: for `π : R →ₐ[k] k`, `∃ N, (ker π) ^ N ≤ I`, and
`Module.Finite k (R ⧸ I)`, `Module.length R (R ⧸ I) = (Module.finrank k (R ⧸ I) : ℕ∞)`. -/
theorem length_quotient_eq_finrank_of_pow_ker_le (π : R →ₐ[k] k) {I : Ideal R}
    (hpow : ∃ N : ℕ, (RingHom.ker π.toRingHom) ^ N ≤ I) [Module.Finite k (R ⧸ I)] :
    Module.length R (R ⧸ I) = (Module.finrank k (R ⧸ I) : ℕ∞) := by
  rw [length_quotient_eq_length_of_pow_ker_le π hpow, Module.length_eq_finrank k (R ⧸ I)]

/-- Under `∃ N, (ker π) ^ N ≤ I` and `Module.Finite k (R ⧸ I)`, `Module.length R (R ⧸ I) ≠ ⊤`. -/
theorem length_quotient_ne_top_of_pow_ker_le (π : R →ₐ[k] k) {I : Ideal R}
    (hpow : ∃ N : ℕ, (RingHom.ker π.toRingHom) ^ N ≤ I) [Module.Finite k (R ⧸ I)] :
    Module.length R (R ⧸ I) ≠ ⊤ := by
  rw [length_quotient_eq_finrank_of_pow_ker_le π hpow]; exact ENat.natCast_ne_top _

/-- Under `∃ N, (ker π) ^ N ≤ I` and `Module.Finite k (R ⧸ I)`,
`(Module.length R (R ⧸ I)).toNat = Module.finrank k (R ⧸ I)`. -/
theorem length_quotient_toNat_eq_finrank_of_pow_ker_le (π : R →ₐ[k] k) {I : Ideal R}
    (hpow : ∃ N : ℕ, (RingHom.ker π.toRingHom) ^ N ≤ I) [Module.Finite k (R ⧸ I)] :
    (Module.length R (R ⧸ I)).toNat = Module.finrank k (R ⧸ I) := by
  rw [length_quotient_eq_finrank_of_pow_ker_le π hpow, ENat.toNat_natCast]

end Ideal

end LengthFinrankBridge

/-! ### Existence of `p ^ e`-linear functionals on fields -/

section FieldFrobeniusFunctional

private def FrobVec (k : Type*) (_p _e : ℕ) : Type _ := k

private instance {k : Type*} [AddCommGroup k] (p e : ℕ) : AddCommGroup (FrobVec k p e) :=
  inferInstanceAs (AddCommGroup k)

private instance {k : Type*} [Field k] (p e : ℕ) [ExpChar k p] : Module k (FrobVec k p e) :=
  Module.compHom k (iterateFrobenius k p e)

namespace Field

/-- Over **any** field `k` (perfect or imperfect) with exponential characteristic `p`, any nonzero
`c : k`, and any `e : ℕ`, there exists `α : k →+ k` with `α (a ^ (p ^ e) * y) = a * α y` for all
`a, y : k` and `α c = 1`. -/
theorem exists_addMonoidHom_frobenius_apply_one {k : Type*} [Field k] (p : ℕ) [ExpChar k p]
    (e : ℕ) {c : k} (hc : c ≠ 0) :
    ∃ α : k →+ k, (∀ a y : k, α (a ^ (p ^ e) * y) = a * α y) ∧ α c = 1 := by
  let f : k →ₗ[k] FrobVec k p e := LinearMap.toSpanSingleton k (FrobVec k p e) (c : FrobVec k p e)
  have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.mpr fun a ha ↦ by
    have hpow : a ^ (p ^ e) = 0 := (mul_eq_zero.mp (ha : a ^ (p ^ e) * c = 0)).resolve_right hc
    by_contra ha0; exact pow_ne_zero _ ha0 hpow
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hker
  refine ⟨⟨⟨fun y ↦ g (y : FrobVec k p e), g.map_zero⟩,
      fun x y ↦ g.map_add (x : FrobVec k p e) (y : FrobVec k p e)⟩,
    fun a y ↦ g.map_smul a (y : FrobVec k p e), ?_⟩
  have h1 := LinearMap.congr_fun hg 1
  change g ((1 : k) ^ (p ^ e) * c : FrobVec k p e) = 1 at h1
  rwa [one_pow, one_mul] at h1

end Field

end FieldFrobeniusFunctional

/-! ### Domain-authentic `[Nontrivial]` witnesses on `Polynomial k` -/

namespace Polynomial

section PolynomialWitnesses

open _root_.Polynomial

variable (k : Type*) [Field k]

private noncomputable def quotientSpanXPowEquivPi (n : ℕ) :
    (k[X] ⧸ Ideal.span {(X : k[X]) ^ n}) ≃ₗ[k] (Fin n → k) := by
  let toFunLin : k[X] →ₗ[k] (Fin n → k) :=
    { toFun := fun f i ↦ f.coeff (i : ℕ)
      map_add' := fun f g ↦ by ext i; exact coeff_add f g i
      map_smul' := fun c f ↦ by ext i; simp }
  have hker : (Ideal.span {(X : k[X]) ^ n}).restrictScalars k ≤ LinearMap.ker toFunLin := by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp (hf : f ∈ Ideal.span {(X : k[X]) ^ n})
    rw [LinearMap.mem_ker]; ext i; simp [toFunLin, coeff_X_pow_mul', not_le.mpr i.isLt]
  let fwd := Submodule.liftQ ((Ideal.span {(X : k[X]) ^ n}).restrictScalars k) toFunLin hker
  let invLin : (Fin n → k) →ₗ[k] (k[X] ⧸ Ideal.span {(X : k[X]) ^ n}) :=
    { toFun := fun v ↦ Ideal.Quotient.mk _ (∑ i : Fin n, monomial (i : ℕ) (v i))
      map_add' := fun u v ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        change Ideal.Quotient.mk _ (∑ i : Fin n, monomial (i : ℕ) (c * u i)) =
          c • Ideal.Quotient.mk _ (∑ i : Fin n, monomial (i : ℕ) (u i))
        rw [show ∑ i : Fin n, monomial (i : ℕ) (c * u i) =
          C c * ∑ i : Fin n, monomial (i : ℕ) (u i) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (C_mul_monomial ..).symm,
          map_mul, Algebra.smul_def]; rfl }
  refine LinearEquiv.ofLinearMap fwd invLin (LinearMap.ext fun v ↦ ?_) (LinearMap.ext fun q ↦ ?_)
  · funext i
    change (∑ j : Fin n, monomial (j : ℕ) (v j)).coeff (i : ℕ) = v i
    rw [show (∑ j : Fin n, monomial (j : ℕ) (v j)).coeff (i : ℕ) =
      ∑ j : Fin n, (monomial (j : ℕ) (v j)).coeff (i : ℕ) from map_sum (lcoeff k (i : ℕ)) _ _,
      Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [coeff_monomial, Fin.val_injective.ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk _ (∑ i : Fin n, monomial (i : ℕ) (f.coeff i)) = Ideal.Quotient.mk _ f
    rw [eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, show (∑ i : Fin n, monomial (i : ℕ) (f.coeff i)).coeff d =
      ∑ i : Fin n, (monomial (i : ℕ) (f.coeff i)).coeff d from map_sum (lcoeff k d) _ _,
      Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro j _ hjd; simp [coeff_monomial, show (j : ℕ) ≠ d from fun h ↦ hjd (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `k[X] ⧸ Ideal.span {X ^ n}` is finite-dimensional over `k` of dimension `n`. -/
theorem finrank_quotient_span_X_pow (n : ℕ) :
    Module.finrank k (k[X] ⧸ Ideal.span {(X : k[X]) ^ n}) = n := by
  rw [(quotientSpanXPowEquivPi k n).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- `k[X] ⧸ Ideal.span {X ^ n}` has `k[X]`-module length equal to `n`. -/
theorem length_quotient_span_X_pow (n : ℕ) :
    Module.length k[X] (k[X] ⧸ Ideal.span {(X : k[X]) ^ n}) = n := by
  have : Module.Finite k (k[X] ⧸ Ideal.span {(X : k[X]) ^ n}) :=
    Module.Finite.equiv (quotientSpanXPowEquivPi k n).symm
  have hker : RingHom.ker (aeval (0 : k) : k[X] →ₐ[k] k).toRingHom = Ideal.span {(X : k[X])} := by
    ext f; simp [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero]
  rw [Ideal.length_quotient_eq_finrank_of_pow_ker_le (aeval (0 : k))
    ⟨n, by rw [hker, Ideal.span_singleton_pow]⟩, finrank_quotient_span_X_pow]

/-- For any field `k`, `m : ℕ`, and `p ≠ 0`, `Ideal.span {X ^ m}` has Hilbert–Kunz multiplicity
`m` at dimension `1`. -/
theorem hasHilbertKunzMultiplicity_span_X_pow {p : ℕ} (hp : p ≠ 0) (m : ℕ) :
    Ideal.HasHilbertKunzMultiplicity (Ideal.span {(X : k[X]) ^ m}) p 1 m := by
  have hbr : ∀ e, (Ideal.span {(X : k[X]) ^ m}).bracketPow (p ^ e) =
      Ideal.span {(X : k[X]) ^ (m * p ^ e)} := fun e ↦ by
    rw [Ideal.span_singleton_bracketPow, ← pow_mul]
  refine ⟨fun e ↦ by rw [hbr e, length_quotient_span_X_pow]; exact ENat.natCast_ne_top _, ?_⟩
  rw [show Ideal.hilbertKunzRatio (Ideal.span {(X : k[X]) ^ m}) p 1 = fun _ ↦ (m : ℝ) from
    _root_.funext fun e ↦ by
      rw [Ideal.hilbertKunzRatio_def, hbr e, length_quotient_span_X_pow, ENat.toNat_natCast,
        pow_one, Nat.cast_mul]
      exact mul_div_cancel_right₀ (m : ℝ) (by exact_mod_cast pow_ne_zero e hp)]
  exact tendsto_const_nhds

/-- `PaperLib.Ideal.hilbertKunzMultiplicity` of `Ideal.span {X ^ m}` at dimension `1` equals `m`. -/
theorem hilbertKunzMultiplicity_span_X_pow {p : ℕ} (hp : p ≠ 0) (m : ℕ) :
    Ideal.hilbertKunzMultiplicity (Ideal.span {(X : k[X]) ^ m}) p 1 = m :=
  (hasHilbertKunzMultiplicity_span_X_pow k hp m).hilbertKunzMultiplicity_eq

/-- Positive `[Nontrivial]` witness: `Ideal.span {X}` in `k[X]` has Hilbert–Kunz
multiplicity `1` at dimension `1`. -/
theorem hasHilbertKunzMultiplicity_span_X (p : ℕ) [ExpChar k p] :
    Ideal.HasHilbertKunzMultiplicity (Ideal.span {(X : k[X])}) p 1 1 := by
  simpa only [pow_one, Nat.cast_one] using
    hasHilbertKunzMultiplicity_span_X_pow k (expChar_pos k p).ne' 1

/-- In `k[X]` with `[ExpChar k p]`, `hilbertKunzMultiplicity` of `Ideal.span {X}` equals `1`. -/
theorem hilbertKunzMultiplicity_span_X (p : ℕ) [ExpChar k p] :
    Ideal.hilbertKunzMultiplicity (Ideal.span {(X : k[X])}) p 1 = 1 :=
  (hasHilbertKunzMultiplicity_span_X k p).hilbertKunzMultiplicity_eq

/-- In `k[X]` with `p ≠ 0`, `Ideal.span {X ^ 2}` has Hilbert–Kunz multiplicity `2` at `d = 1`. -/
theorem hasHilbertKunzMultiplicity_span_X_sq {p : ℕ} (hp : p ≠ 0) :
    Ideal.HasHilbertKunzMultiplicity (Ideal.span {(X : k[X]) ^ 2}) p 1 2 := by
  simpa only [Nat.cast_ofNat] using hasHilbertKunzMultiplicity_span_X_pow k hp 2

/-- In `k[X]` with `p ≠ 0`, `hilbertKunzMultiplicity` of `Ideal.span {X ^ 2}` equals `2`. -/
theorem hilbertKunzMultiplicity_span_X_sq {p : ℕ} (hp : p ≠ 0) :
    Ideal.hilbertKunzMultiplicity (Ideal.span {(X : k[X]) ^ 2}) p 1 = 2 :=
  (hasHilbertKunzMultiplicity_span_X_sq k hp).hilbertKunzMultiplicity_eq

/-- Over any field `k` (perfect or imperfect) with `[ExpChar k p]`, the `e`-th Frobenius
splitting ideal of `Ideal.span {X}` in `k[X]` equals `Ideal.span {X ^ (p ^ e)}`. -/
theorem frobeniusSplittingIdeal_span_X (p : ℕ) [ExpChar k p] (e : ℕ) :
    Ideal.frobeniusSplittingIdeal (Ideal.span {(X : k[X])}) p e =
      Ideal.span {(X : k[X]) ^ (p ^ e)} := by
  refine le_antisymm ?_ (by
    rw [← Ideal.span_singleton_bracketPow]
    exact Ideal.bracketPow_le_frobeniusSplittingIdeal _ p e)
  intro f hf
  rw [Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro j hj; by_contra hc
  have hqpos : 0 < p ^ e := expChar_pow_pos k p e
  obtain ⟨α, hα_lin, hα_one⟩ := Field.exists_addMonoidHom_frobenius_apply_one p e hc
  let term : ℕ → k → k[X] := fun n c ↦
    if n % p ^ e = j then monomial (n / p ^ e) (α c) else 0
  have hterm0 : ∀ n, term n 0 = 0 := fun n ↦ by simp [term]
  let φ : k[X] →+ k[X] :=
    ⟨⟨fun g ↦ g.sum term, sum_zero_index term⟩, fun g₁ g₂ ↦
      sum_add_index g₁ g₂ term hterm0 fun n c₁ c₂ ↦ by
        by_cases h : n % p ^ e = j <;> simp [term, h, map_add]⟩
  have hφ_mon : ∀ n c, φ (monomial n c) = term n c := fun n c ↦
    sum_monomial_index c term (hterm0 n)
  have hφ_lin : ∀ a y : k[X], φ (a ^ (p ^ e) * y) = a * φ y := fun a ↦ by
    induction a using _root_.Polynomial.induction_on' with
    | add a₁ a₂ ih₁ ih₂ =>
      intro y; rw [add_pow_expChar_pow a₁ a₂ p e, add_mul, map_add, ih₁ y, ih₂ y, add_mul]
    | monomial i u =>
      intro y
      induction y using _root_.Polynomial.induction_on' with
      | add y₁ y₂ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]
      | monomial n v =>
        rw [monomial_pow, monomial_mul_monomial, hφ_mon, hφ_mon]
        have hmod : (i * p ^ e + n) % p ^ e = n % p ^ e := by
          rw [add_comm, Nat.add_mul_mod_self_right]
        by_cases h : n % p ^ e = j
        · have hdiv : (i * p ^ e + n) / p ^ e = i + n / p ^ e := by
            rw [mul_comm, Nat.mul_add_div hqpos]
          simp only [term, hmod, h, ↓reduceIte, hdiv, hα_lin, monomial_mul_monomial]
        · simp only [term, hmod, h, ↓reduceIte, mul_zero]
  have hmem : (φ f).coeff 0 = 0 := by
    simpa only [Ideal.mem_span_singleton, X_dvd_iff] using hf φ hφ_lin
  have hcoeff0 : (φ f).coeff 0 = α (f.coeff j) := by
    change (f.sum term).coeff 0 = α (f.coeff j)
    rw [_root_.Polynomial.sum, show (∑ n ∈ f.support, term n (f.coeff n)).coeff 0 =
      ∑ n ∈ f.support, (term n (f.coeff n)).coeff 0 from map_sum (lcoeff k 0) _ _,
      Finset.sum_eq_single j]
    · simp only [term, Nat.mod_eq_of_lt hj, ↓reduceIte, Nat.div_eq_of_lt hj, coeff_monomial_same]
    · intro n _ hnj
      by_cases hmod : n % p ^ e = j
      · have hdiv_ne : n / p ^ e ≠ 0 := fun h0 ↦ hnj <| by
          calc n = p ^ e * (n / p ^ e) + n % p ^ e := (Nat.div_add_mod n (p ^ e)).symm
            _ = j := by rw [h0, hmod, mul_zero, zero_add]
        simp [term, hmod, coeff_monomial, hdiv_ne]
      · simp [term, hmod]
    · intro h; exact absurd (mem_support_iff.mpr hc) h
  exact one_ne_zero (hα_one.symm.trans (hcoeff0.symm.trans hmem))

/-- Positive `[Nontrivial]` witness: `Ideal.span {X}` in `k[X]` has $F$-signature `1`. -/
theorem hasFSignature_span_X (p : ℕ) [ExpChar k p] :
    Ring.HasFSignature p 1 (Ideal.span {(X : k[X])}) 1 := by
  refine ⟨fun e ↦ by
    rw [frobeniusSplittingIdeal_span_X k p e, length_quotient_span_X_pow]
    exact ENat.natCast_ne_top _, ?_⟩
  rw [show (fun e ↦ Ring.fSignatureRatio p 1 e (Ideal.span {(X : k[X])})) = fun _ ↦ 1 from
    _root_.funext fun e ↦ by
      rw [Ring.fSignatureRatio_def, frobeniusSplittingIdeal_span_X k p e,
        length_quotient_span_X_pow, ENat.toNat_natCast, pow_one]
      exact div_self (by exact_mod_cast (expChar_pow_pos k p e).ne')]
  exact tendsto_const_nhds

/-- In `k[X]` with `[ExpChar k p]`, `PaperLib.Ring.fSignature` of `Ideal.span {X}` equals `1`. -/
theorem fSignature_span_X (p : ℕ) [ExpChar k p] :
    Ring.fSignature p 1 (Ideal.span {(X : k[X])}) = 1 :=
  (hasFSignature_span_X k p).fSignature_eq

/-- As a module over itself, `k[X]` has infinite length `⊤`. -/
theorem length_self_eq_top : Module.length k[X] k[X] = ⊤ :=
  ENat.eq_top_iff_forall_ge.mpr fun n ↦ by
    have hle := Module.length_le_of_surjective
      (Ideal.span {(X : k[X]) ^ n}).mkQ (Ideal.span {(X : k[X]) ^ n}).mkQ_surjective
    rwa [length_quotient_span_X_pow] at hle

/-- Negative `[Nontrivial]` witness: `(⊥ : Ideal k[X])` has no finite Hilbert–Kunz multiplicity. -/
theorem not_hasHilbertKunzMultiplicity_bot (p d : ℕ) (c : ℝ) :
    ¬ Ideal.HasHilbertKunzMultiplicity (⊥ : Ideal k[X]) p d c := fun h ↦ by
  have h0 := h.length_ne_top 0
  rw [pow_zero, Ideal.bracketPow_one, (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq,
    length_self_eq_top] at h0; exact h0 rfl

/-- Negative `[Nontrivial]` witness: `(⊥ : Ideal k[X])` has no $F$-signature. -/
theorem not_hasFSignature_bot (p d : ℕ) (c : ℝ) :
    ¬ Ring.HasFSignature p d (⊥ : Ideal k[X]) c := fun h ↦ by
  have h0 := h.length_ne_top 0
  rw [Ideal.frobeniusSplittingIdeal_zero_exp, (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq,
    length_self_eq_top] at h0; exact h0 rfl

/-- The dual-numbers ring `k[X] ⧸ Ideal.span {X ^ 2}` is nontrivial over any field `k`. -/
theorem nontrivial_quotient_span_X_sq : Nontrivial (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2}) := by
  rw [← Module.length_pos_iff (R := k[X]), length_quotient_span_X_pow]; exact two_pos

private theorem length_dualNumbers_self :
    Module.length (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2})
      (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2}) = 2 := by
  rw [← Module.length_eq_of_surjective (S := k[X]) Ideal.Quotient.mk_surjective,
    length_quotient_span_X_pow]; norm_cast

private theorem length_dualNumbers_quotient_ne_top
    (J : Ideal (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2})) :
    Module.length (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2})
      ((k[X] ⧸ Ideal.span {(X : k[X]) ^ 2}) ⧸ J) ≠ ⊤ := by
  have hle := Module.length_le_of_surjective J.mkQ J.mkQ_surjective
  rw [length_dualNumbers_self] at hle
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hle

private theorem dualNumbers_X_pow_eq_zero {p e : ℕ} (hp : 1 < p) (he : 1 ≤ e) :
    (Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) X) ^ (p ^ e) = 0 := by
  have h2le : 2 ≤ p ^ e :=
    (by rw [pow_one]; omega : 2 ≤ p ^ 1).trans (Nat.pow_le_pow_right (by omega) he)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2le
  have hsq : (Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) X) ^ 2 = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {(X : k[X]) ^ 2})).mpr (Ideal.subset_span rfl)
  rw [hm, pow_add, hsq, zero_mul]

/-- Separation witness on dual numbers `k[X] ⧸ Ideal.span {X ^ 2}`: for `1 < p` and `1 ≤ e`,
the `e`-th Frobenius splitting ideal of `Ideal.span {mk X}` equals `⊤`. -/
theorem frobeniusSplittingIdeal_dualNumbers_eq_top {p e : ℕ} (hp : 1 < p) (he : 1 ≤ e) :
    Ideal.frobeniusSplittingIdeal
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) X}) p e = ⊤ := by
  let I₂ : Ideal k[X] := Ideal.span {(X : k[X]) ^ 2}
  let xbar : k[X] ⧸ I₂ := Ideal.Quotient.mk I₂ X
  rw [Ideal.frobeniusSplittingIdeal_eq_top_iff]; intro φ hφ
  have hmul : xbar * φ 1 = 0 := by
    have := hφ xbar 1
    rw [dualNumbers_X_pow_eq_zero k hp he, zero_mul, map_zero] at this; exact this.symm
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (φ 1)
  rw [← hg] at hmul ⊢
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (hmul : Ideal.Quotient.mk I₂ (X * g) = 0))
  have hdvd : (X : k[X]) ∣ g := ⟨h, mul_left_cancel₀ (X_ne_zero (R := k)) <| by
    calc X * g = X ^ 2 * h := hh
      _ = X * (X * h) := by ring⟩
  obtain ⟨q, rfl⟩ := hdvd
  exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk I₂ q, rfl⟩

/-- On dual numbers `k[X] ⧸ Ideal.span {X ^ 2}`, `Ideal.span {mk X}` has $F$-signature `0` for
every `1 < p` and every `d : ℕ`. -/
theorem hasFSignature_dualNumbers {p : ℕ} (hp : 1 < p) (d : ℕ) :
    Ring.HasFSignature p d
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) X}) 0 := by
  refine ⟨fun e ↦ length_dualNumbers_quotient_ne_top k _, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with e he
  symm
  rw [Ring.fSignatureRatio_def, frobeniusSplittingIdeal_dualNumbers_eq_top k hp he,
    Ideal.length_quotient_top, ENat.toNat_zero, Nat.cast_zero, zero_div]

/-- On dual numbers `k[X] ⧸ Ideal.span {X ^ 2}`, `PaperLib.Ring.fSignature` of `Ideal.span {mk X}`
is `0`. -/
theorem fSignature_dualNumbers {p : ℕ} (hp : 1 < p) (d : ℕ) :
    Ring.fSignature p d
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) X}) = 0 :=
  (hasFSignature_dualNumbers k hp d).fSignature_eq

/-- On dual numbers `k[X] ⧸ Ideal.span {X ^ 2}`, `Ideal.span {mk X}` has Hilbert–Kunz
multiplicity `2` at dimension `0` for every `1 < p`. -/
theorem hasHilbertKunzMultiplicity_dualNumbers {p : ℕ} (hp : 1 < p) :
    Ideal.HasHilbertKunzMultiplicity
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) X}) p 0 2 := by
  refine ⟨fun e ↦ length_dualNumbers_quotient_ne_top k _, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with e he
  have hbr : (Ideal.span {Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) X}).bracketPow (p ^ e) =
      ⊥ := by
    rw [Ideal.span_singleton_bracketPow, dualNumbers_X_pow_eq_zero k hp he,
      Ideal.span_singleton_zero]
  symm
  rw [Ideal.hilbertKunzRatio_def, hbr, pow_zero, div_one,
    (Submodule.quotEquivOfEqBot (⊥ : Ideal (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2})) rfl).length_eq,
    length_dualNumbers_self]
  norm_num

/-- On dual numbers `k[X] ⧸ Ideal.span {X ^ 2}`, `hilbertKunzMultiplicity` of `Ideal.span {mk X}`
at dimension `0` equals `2`. -/
theorem hilbertKunzMultiplicity_dualNumbers {p : ℕ} (hp : 1 < p) :
    Ideal.hilbertKunzMultiplicity
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) X}) p 0 = 2 :=
  (hasHilbertKunzMultiplicity_dualNumbers k hp).hilbertKunzMultiplicity_eq

/-- Strict separation on the nontrivial non-regular ring `k[X] ⧸ Ideal.span {X ^ 2}`: for
`1 < p`, the $F$-signature (`0`) is strictly smaller than the Hilbert–Kunz multiplicity (`2`). -/
theorem fSignature_lt_hilbertKunzMultiplicity_dualNumbers {p : ℕ} (hp : 1 < p) :
    Ring.fSignature p 0 (Ideal.span {Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) X}) <
      Ideal.hilbertKunzMultiplicity
        (Ideal.span {Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 2}) X}) p 0 := by
  rw [fSignature_dualNumbers k hp 0, hilbertKunzMultiplicity_dualNumbers k hp]; norm_num

end PolynomialWitnesses

end Polynomial

end PaperLib
