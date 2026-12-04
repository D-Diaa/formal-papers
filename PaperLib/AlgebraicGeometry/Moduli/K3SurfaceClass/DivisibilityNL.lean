module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ModularYukawaCalculus.WeightTenWeil
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.PolarizedLattice.K3Lattice

/-!
# Lattice Divisibility, Reduced GW Möbius Inversion, and Refined Noether–Lefschetz Reconstruction

Under standard Lean axioms, lattice divisibility, genus-$0$ Aspinwall–Morrison Möbius inversion,
and refined Noether–Lefschetz reconstruction on integral lattices and bordered Gram matrices:

* `intrinsicDivisibility`, `latticeElemDivisibility` (with unimodular/self-dual agreement), and
  `k3AmbientDivisibility` (with primitivity characterization on `k3Lattice`).
* `aspinwallMorrisonGenusZero`, `bpsFromGWGenusZero`, `k3BPSFromReducedGW`, and
  `reducedGW_eq_aspinwallMorrison_of_ray`.
* `tupleGcd`, `gramPreimageDivisibility`, `borderedNLDiscriminant_scale`,
  `primitiveNLFromUnrefined`, `refinedNLFromUnrefined`, and the uniqueness theorems
  `eq_refinedNLFromUnrefined` and `eq_refinedNLFromUnrefined_of_isUnit`.

## Main declarations

* `PaperLib.AlgebraicGeometry.intrinsicDivisibility`,
  `PaperLib.AlgebraicGeometry.latticeElemDivisibility`,
  `PaperLib.AlgebraicGeometry.latticeElemDivisibility_eq_intrinsicDivisibility`,
  `PaperLib.AlgebraicGeometry.k3AmbientDivisibility`,
  `PaperLib.AlgebraicGeometry.k3AmbientDivisibility_eq_one_iff`,
  `PaperLib.AlgebraicGeometry.aspinwallMorrisonGenusZero`,
  `PaperLib.AlgebraicGeometry.bpsFromGWGenusZero`,
  `PaperLib.AlgebraicGeometry.k3BPSFromReducedGW`,
  `PaperLib.AlgebraicGeometry.reducedGW_eq_aspinwallMorrison_of_ray`,
  `PaperLib.AlgebraicGeometry.tupleGcd`,
  `PaperLib.AlgebraicGeometry.gramPreimageDivisibility`,
  `PaperLib.AlgebraicGeometry.gramPreimageDivisibility_eq_tupleGcd_of_isUnit`,
  `PaperLib.AlgebraicGeometry.borderedNLDiscriminant_scale`,
  `PaperLib.AlgebraicGeometry.primitiveNLFromUnrefined`,
  `PaperLib.AlgebraicGeometry.primitiveNLFromUnrefined_of_borderedNLDiscriminant_eq_zero`,
  `PaperLib.AlgebraicGeometry.refinedNLFromUnrefined`,
  `PaperLib.AlgebraicGeometry.refinedNLFromUnrefined_of_borderedNLDiscriminant_eq_zero`,
  `PaperLib.AlgebraicGeometry.refinedNLFromUnrefined_of_borderedNLDiscriminant_eq_zero_of_isUnit`,
  `PaperLib.AlgebraicGeometry.refinedNLFromUnrefined_one_of_nonneg`,
  `PaperLib.AlgebraicGeometry.eq_refinedNLFromUnrefined`,
  `PaperLib.AlgebraicGeometry.eq_refinedNLFromUnrefined_of_isUnit`.

## References

* P. S. Aspinwall and D. R. Morrison, *Topological field theory and rational curves*,
  Comm. Math. Phys. 151 (1993), 245–262, DOI 10.1007/bf02096768.
* R. E. Borcherds, *The Gross–Kohnen–Zagier theorem in higher dimensions*,
  Duke Math. J. 97 (1999), 219–233, DOI 10.1215/s0012-7094-99-09710-7.
* D. Huybrechts, *Lectures on K3 Surfaces*, Cambridge Univ. Press, 2016,
  DOI 10.1017/cbo9781316594193.
* S. Katz, A. Klemm, and C. Vafa, *M-theory, topological strings and spinning black holes*,
  Adv. Theor. Math. Phys. 3 (1999), 1445–1537, DOI 10.4310/atmp.1999.v3.n5.a6.
* D. Maulik and R. Pandharipande, *Gromov–Witten theory and Noether–Lefschetz theory*,
  DOI 10.48550/arxiv.0705.1653.
* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*,
  Math. USSR-Izv. 14 (1980), 103–167, DOI 10.1070/im1980v014n01abeh001060.
* R. Pandharipande and R. P. Thomas, *The Katz–Klemm–Vafa conjecture for surfaces*,
  Forum Math. Pi 4 (2016), DOI 10.1017/fmp.2016.2.
-/

public section

open Module TauCeti.IntegralLattice AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

section LatticeDivisibility
variable {P : Type*} [AddCommGroup P]

/-- **Intrinsic lattice divisibility** `div_lat(x) ∈ ℕ` of `x ∈ P`: nonnegative generator of the
dual evaluation ideal `{φ(x) | φ ∈ Hom_ℤ(P, ℤ)} ⊆ ℤ`. -/
@[expose] noncomputable def intrinsicDivisibility (x : P) : ℕ :=
  (Submodule.IsPrincipal.generator
    (LinearMap.range (LinearMap.applyₗ x : Module.Dual ℤ P →ₗ[ℤ] ℤ))).natAbs

/-- Definitional unfolding of `intrinsicDivisibility x` as the `natAbs` of the principal-ideal
generator of `{φ x | φ ∈ Module.Dual ℤ P}`. -/
theorem intrinsicDivisibility_def (x : P) :
    intrinsicDivisibility x =
      (Submodule.IsPrincipal.generator
        (LinearMap.range (LinearMap.applyₗ x : Module.Dual ℤ P →ₗ[ℤ] ℤ))).natAbs := rfl

/-- The zero vector has `intrinsicDivisibility 0 = 0`. -/
@[simp, grind =] theorem intrinsicDivisibility_zero : intrinsicDivisibility (0 : P) = 0 := by
  simp [intrinsicDivisibility]

/-- A natural number `m` divides `intrinsicDivisibility x` iff `(m : ℤ)` divides `φ x` for every
`ℤ`-linear functional `φ : Module.Dual ℤ P`. -/
@[grind =] theorem dvd_intrinsicDivisibility_iff (x : P) (m : ℕ) :
    m ∣ intrinsicDivisibility x ↔ ∀ φ : Module.Dual ℤ P, (m : ℤ) ∣ φ x := by
  let I : Ideal ℤ := LinearMap.range (LinearMap.applyₗ x : Module.Dual ℤ P →ₗ[ℤ] ℤ)
  have hmem : ∀ k : ℤ, k ∈ I ↔ (intrinsicDivisibility x : ℤ) ∣ k := fun k ↦ by
    rw [Submodule.IsPrincipal.mem_iff_generator_dvd]
    exact ⟨fun h ↦ Int.natAbs_dvd_self.trans h, fun h ↦ Int.dvd_natAbs_self.trans h⟩
  refine ⟨fun hm φ ↦ (Int.ofNat_dvd.mpr hm).trans ((hmem (φ x)).mp ⟨φ, rfl⟩), fun hall ↦ ?_⟩
  obtain ⟨φ, hφ⟩ : (intrinsicDivisibility x : ℤ) ∈ I := (hmem _).mpr dvd_rfl
  exact Int.ofNat_dvd.mp (hφ ▸ hall φ)

/-- Negating `x` preserves `intrinsicDivisibility`. -/
@[simp, grind =] theorem intrinsicDivisibility_neg (x : P) :
    intrinsicDivisibility (-x) = intrinsicDivisibility x := by
  apply Nat.dvd_antisymm <;> rw [dvd_intrinsicDivisibility_iff] <;> intro φ
  · simpa using (dvd_intrinsicDivisibility_iff (-x) _).mp dvd_rfl (-φ)
  · simpa using (dvd_intrinsicDivisibility_iff x _).mp dvd_rfl (-φ)

/-- Scalar multiplication law `div_lat(c • x) = |c| * div_lat(x)` for `intrinsicDivisibility`. -/
theorem intrinsicDivisibility_zsmul (c : ℤ) (x : P) :
    intrinsicDivisibility (c • x) = c.natAbs * intrinsicDivisibility x := by
  apply Nat.dvd_antisymm
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · obtain ⟨φ, hφ⟩ : (intrinsicDivisibility (c • x) : ℤ) ∈
          LinearMap.range (LinearMap.applyₗ (c • x) : Module.Dual ℤ P →ₗ[ℤ] ℤ) :=
        (Submodule.IsPrincipal.mem_iff_generator_dvd _).mpr Int.dvd_natAbs_self
      have hφ' : c * φ x = (intrinsicDivisibility (c • x) : ℤ) := by
        simpa [LinearMap.applyₗ_apply_apply, map_smul, smul_eq_mul] using hφ
      obtain ⟨k, hk⟩ : c.natAbs ∣ intrinsicDivisibility (c • x) :=
        Int.ofNat_dvd.mp (Int.natAbs_dvd_self.trans ⟨φ x, hφ'.symm⟩)
      refine hk ▸ mul_dvd_mul_left c.natAbs ((dvd_intrinsicDivisibility_iff x k).mpr fun ψ ↦ ?_)
      have hψ := (dvd_intrinsicDivisibility_iff (c • x) (c.natAbs * k)).mp (hk ▸ dvd_rfl) ψ
      simp only [map_smul, smul_eq_mul, Nat.cast_mul] at hψ
      exact (mul_dvd_mul_iff_left hc).mp
        ((mul_dvd_mul_right (Int.dvd_natAbs_self (a := c)) (k : ℤ)).trans hψ)
  · rw [dvd_intrinsicDivisibility_iff]; intro φ
    simp only [map_smul, smul_eq_mul, Nat.cast_mul, Int.natCast_natAbs]
    exact mul_dvd_mul (abs_dvd_self c) ((dvd_intrinsicDivisibility_iff x _).mp dvd_rfl φ)

/-- Natural-number scaling law `intrinsicDivisibility (m • x) = m * intrinsicDivisibility x`. -/
@[simp, grind =] theorem intrinsicDivisibility_nsmul (m : ℕ) (x : P) :
    intrinsicDivisibility (m • x) = m * intrinsicDivisibility x := by
  simpa [natCast_zsmul] using intrinsicDivisibility_zsmul (m : ℤ) x

/-- On any free `ℤ`-module `P`, `intrinsicDivisibility x = 1` iff `x` is primitive. -/
theorem intrinsicDivisibility_eq_one_iff [Module.Free ℤ P] (x : P) :
    intrinsicDivisibility x = 1 ↔ x ≠ 0 ∧ ∀ (w : P) (d : ℤ), d • w = x → IsUnit d := by
  constructor
  · intro h1
    let I : Ideal ℤ := LinearMap.range (LinearMap.applyₗ x : Module.Dual ℤ P →ₗ[ℤ] ℤ)
    have hmem : Submodule.IsPrincipal.generator I ∈ I := Submodule.IsPrincipal.generator_mem I
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℤ P, φ x = 1 := by
      rcases Int.natAbs_eq_iff.mp h1 with hg1 | hg1
      · rw [Nat.cast_one] at hg1; exact hg1 ▸ hmem
      · rw [Nat.cast_one] at hg1
        obtain ⟨ψ, hψ⟩ := hg1 ▸ hmem; exact ⟨-ψ, by simpa using congrArg Neg.neg hψ⟩
    refine ⟨fun h0 ↦ by simp [h0] at hφ, fun w d hdw ↦ ?_⟩
    exact isUnit_iff_exists_inv.mpr ⟨φ w, by simpa [← hdw, map_zsmul, smul_eq_mul] using hφ⟩
  · rintro ⟨_, hprim⟩
    classical
    let b := Module.Free.chooseBasis ℤ P
    set g : ℕ := intrinsicDivisibility x
    have hdvd_coord : ∀ i, (g : ℤ) ∣ b.repr x i := fun i ↦
      (dvd_intrinsicDivisibility_iff x g).mp dvd_rfl (b.coord i)
    let w : P := b.repr.symm (Finsupp.mapRange (fun z : ℤ ↦ z / (g : ℤ)) (by simp) (b.repr x))
    have hgw : (g : ℤ) • w = x := by
      apply b.repr.injective; ext i
      simp only [w, map_zsmul, LinearEquiv.apply_symm_apply]
      exact Int.mul_ediv_cancel' (hdvd_coord i)
    simpa using Int.isUnit_iff_natAbs_eq.mp (hprim w (g : ℤ) hgw)

/-- **Pairing-ideal lattice divisibility** `div_B(x) ∈ ℕ` of `x ∈ P` for a bilinear form
`B : LinearMap.BilinForm ℤ P`: nonnegative generator of `{B y x | y ∈ P} ⊆ ℤ`. -/
@[expose] noncomputable def latticeElemDivisibility (B : LinearMap.BilinForm ℤ P) (x : P) : ℕ :=
  (Submodule.IsPrincipal.generator (LinearMap.range (B.flip x))).natAbs

/-- Definitional unfolding of `latticeElemDivisibility B x` as the `natAbs` of the principal-ideal
generator of `LinearMap.range (B.flip x)`. -/
theorem latticeElemDivisibility_def (B : LinearMap.BilinForm ℤ P) (x : P) :
    latticeElemDivisibility B x =
      (Submodule.IsPrincipal.generator (LinearMap.range (B.flip x))).natAbs := rfl

/-- The zero vector has `latticeElemDivisibility B 0 = 0`. -/
@[simp, grind =] theorem latticeElemDivisibility_zero (B : LinearMap.BilinForm ℤ P) :
    latticeElemDivisibility B 0 = 0 := by simp [latticeElemDivisibility]

/-- A natural number `m` divides `latticeElemDivisibility B x` iff `(m : ℤ)` divides `B y x` for
every `y : P`. -/
@[grind =] theorem dvd_latticeElemDivisibility_iff (B : LinearMap.BilinForm ℤ P) (x : P)
    (m : ℕ) : m ∣ latticeElemDivisibility B x ↔ ∀ y : P, (m : ℤ) ∣ B y x := by
  let I : Ideal ℤ := LinearMap.range (B.flip x)
  have hmem : ∀ k : ℤ, k ∈ I ↔ (latticeElemDivisibility B x : ℤ) ∣ k := fun k ↦ by
    rw [Submodule.IsPrincipal.mem_iff_generator_dvd]
    exact ⟨fun h ↦ Int.natAbs_dvd_self.trans h, fun h ↦ Int.dvd_natAbs_self.trans h⟩
  refine ⟨fun hm y ↦ (Int.ofNat_dvd.mpr hm).trans ((hmem (B y x)).mp ⟨y, rfl⟩), fun hall ↦ ?_⟩
  obtain ⟨y, hy⟩ : (latticeElemDivisibility B x : ℤ) ∈ I := (hmem _).mpr dvd_rfl
  exact Int.ofNat_dvd.mp (hy ▸ hall y)

/-- Negating `x` preserves `latticeElemDivisibility B`. -/
@[simp, grind =] theorem latticeElemDivisibility_neg (B : LinearMap.BilinForm ℤ P) (x : P) :
    latticeElemDivisibility B (-x) = latticeElemDivisibility B x := by
  apply Nat.dvd_antisymm <;> rw [dvd_latticeElemDivisibility_iff] <;> intro y
  · simpa using (dvd_latticeElemDivisibility_iff B (-x) _).mp dvd_rfl (-y)
  · simpa using (dvd_latticeElemDivisibility_iff B x _).mp dvd_rfl (-y)

/-- Scalar multiplication law `div_B(c • x) = |c| * div_B(x)` for `latticeElemDivisibility`. -/
theorem latticeElemDivisibility_zsmul (B : LinearMap.BilinForm ℤ P) (c : ℤ) (x : P) :
    latticeElemDivisibility B (c • x) = c.natAbs * latticeElemDivisibility B x := by
  apply Nat.dvd_antisymm
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · obtain ⟨y, hy⟩ : (latticeElemDivisibility B (c • x) : ℤ) ∈
          LinearMap.range (B.flip (c • x)) :=
        (Submodule.IsPrincipal.mem_iff_generator_dvd _).mpr Int.dvd_natAbs_self
      have hy' : c * B y x = (latticeElemDivisibility B (c • x) : ℤ) := by
        simpa [LinearMap.flip_apply, map_zsmul, smul_eq_mul] using hy
      obtain ⟨k, hk⟩ : c.natAbs ∣ latticeElemDivisibility B (c • x) :=
        Int.ofNat_dvd.mp (Int.natAbs_dvd_self.trans ⟨B y x, hy'.symm⟩)
      refine hk ▸ mul_dvd_mul_left c.natAbs ((dvd_latticeElemDivisibility_iff B x k).mpr fun z ↦ ?_)
      have hz := (dvd_latticeElemDivisibility_iff B (c • x) (c.natAbs * k)).mp (hk ▸ dvd_rfl) z
      simp only [map_zsmul, smul_eq_mul, Nat.cast_mul] at hz
      exact (mul_dvd_mul_iff_left hc).mp
        ((mul_dvd_mul_right (Int.dvd_natAbs_self (a := c)) (k : ℤ)).trans hz)
  · rw [dvd_latticeElemDivisibility_iff]; intro y
    simp only [map_zsmul, smul_eq_mul, Nat.cast_mul, Int.natCast_natAbs]
    exact mul_dvd_mul (abs_dvd_self c) ((dvd_latticeElemDivisibility_iff B x _).mp dvd_rfl y)

/-- Natural-number scaling law
`latticeElemDivisibility B (m • x) = m * latticeElemDivisibility B x`. -/
@[simp, grind =] theorem latticeElemDivisibility_nsmul (B : LinearMap.BilinForm ℤ P) (m : ℕ)
    (x : P) : latticeElemDivisibility B (m • x) = m * latticeElemDivisibility B x := by
  simpa [natCast_zsmul] using latticeElemDivisibility_zsmul B (m : ℤ) x

/-- Whenever `B : P →ₗ[ℤ] Module.Dual ℤ P` is surjective (in particular, self-dual / unimodular),
`latticeElemDivisibility B x = intrinsicDivisibility x`. -/
theorem latticeElemDivisibility_eq_intrinsicDivisibility {B : LinearMap.BilinForm ℤ P}
    (hB : Function.Surjective B) (x : P) :
    latticeElemDivisibility B x = intrinsicDivisibility x := by
  apply Nat.dvd_antisymm
  · rw [dvd_intrinsicDivisibility_iff]; intro φ; obtain ⟨y, rfl⟩ := hB φ
    exact (dvd_latticeElemDivisibility_iff B x _).mp dvd_rfl y
  · rw [dvd_latticeElemDivisibility_iff]; intro y
    exact (dvd_intrinsicDivisibility_iff x _).mp dvd_rfl (B y)

/-- On any unimodular integral lattice, pairing-ideal divisibility agrees with intrinsic
divisibility. -/
theorem latticeElemDivisibility_eq_intrinsicDivisibility_of_isUnimodular {V : Type*}
    [AddCommGroup V] [Module ℚ V] {L : TauCeti.IntegralLattice V} (hL : L.IsUnimodular)
    (x : L) :
    latticeElemDivisibility L.integralForm x = intrinsicDivisibility x := by
  let _ : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  exact latticeElemDivisibility_eq_intrinsicDivisibility
    (L.isUnimodular_iff_integralForm_bijective.mp hL).2 x

/-- **Ambient K3 lattice divisibility** `k3AmbientDivisibility x := div_{Λ_K3}(x)` on
`k3Lattice`. -/
@[expose] noncomputable def k3AmbientDivisibility (x : k3Lattice) : ℕ :=
  latticeElemDivisibility k3Lattice.integralForm x

/-- Definitional unfolding of `k3AmbientDivisibility x` as
`latticeElemDivisibility k3Lattice.integralForm x`. -/
theorem k3AmbientDivisibility_def (x : k3Lattice) :
    k3AmbientDivisibility x = latticeElemDivisibility k3Lattice.integralForm x := rfl

/-- Because `k3Lattice` is unimodular, `k3AmbientDivisibility x = intrinsicDivisibility x`. -/
theorem k3AmbientDivisibility_eq_intrinsicDivisibility (x : k3Lattice) :
    k3AmbientDivisibility x = intrinsicDivisibility x :=
  latticeElemDivisibility_eq_intrinsicDivisibility_of_isUnimodular isUnimodular_k3Lattice x

/-- The zero class in `k3Lattice` has `k3AmbientDivisibility 0 = 0`. -/
@[simp, grind =] theorem k3AmbientDivisibility_zero : k3AmbientDivisibility 0 = 0 :=
  latticeElemDivisibility_zero k3Lattice.integralForm

/-- Negating `x` preserves `k3AmbientDivisibility`. -/
@[simp, grind =] theorem k3AmbientDivisibility_neg (x : k3Lattice) :
    k3AmbientDivisibility (-x) = k3AmbientDivisibility x :=
  latticeElemDivisibility_neg k3Lattice.integralForm x

/-- Natural-number scaling law `k3AmbientDivisibility (m • x) = m * k3AmbientDivisibility x`. -/
@[simp, grind =] theorem k3AmbientDivisibility_nsmul (m : ℕ) (x : k3Lattice) :
    k3AmbientDivisibility (m • x) = m * k3AmbientDivisibility x :=
  latticeElemDivisibility_nsmul k3Lattice.integralForm m x

/-- A vector `x ∈ k3Lattice` has ambient K3 divisibility `1` iff `x` is primitive in
`k3Lattice`. -/
theorem k3AmbientDivisibility_eq_one_iff (x : k3Lattice) :
    k3AmbientDivisibility x = 1 ↔
      x ≠ 0 ∧ ∀ (w : k3Lattice) (d : ℤ), d • w = x → IsUnit d := by
  rw [k3AmbientDivisibility_eq_intrinsicDivisibility]; exact intrinsicDivisibility_eq_one_iff x

/-- The canonical polarization vector `k3PolVec d` has ambient K3 divisibility `1`. -/
@[simp, grind =] theorem k3AmbientDivisibility_k3PolVec (d : ℤ) :
    k3AmbientDivisibility (k3PolVec d) = 1 :=
  (k3AmbientDivisibility_eq_one_iff _).mpr
    ⟨k3PolVec_ne_zero d, fun _ _ h ↦ isUnit_of_zsmul_eq_k3PolVec h⟩

/-- Concrete non-primitive evaluation: `2 • k3PolVec d` has ambient K3 divisibility `2`. -/
theorem k3AmbientDivisibility_two_nsmul_k3PolVec (d : ℤ) :
    k3AmbientDivisibility ((2 : ℕ) • k3PolVec d) = 2 := by simp

end LatticeDivisibility

section ReducedGWMobiusInversion

/-- Genus-$0$ **Aspinwall–Morrison multiple-cover transform**
`R(m) = ∑_{d ∣ m} d⁻³ · r(m / d)` (vanishing at `m = 0`). -/
@[expose] def aspinwallMorrisonGenusZero (r : ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ d ∈ m.divisors, ((d : ℚ)⁻¹ ^ 3) * r (m / d)

/-- Definitional unfolding of `aspinwallMorrisonGenusZero r m`. -/
theorem aspinwallMorrisonGenusZero_def (r : ℕ → ℚ) (m : ℕ) :
    aspinwallMorrisonGenusZero r m = ∑ d ∈ m.divisors, ((d : ℚ)⁻¹ ^ 3) * r (m / d) := rfl

/-- At `m = 0`, `aspinwallMorrisonGenusZero r 0 = 0`. -/
@[simp, grind =] theorem aspinwallMorrisonGenusZero_zero (r : ℕ → ℚ) :
    aspinwallMorrisonGenusZero r 0 = 0 := by simp [aspinwallMorrisonGenusZero]

/-- At `m = 1`, `aspinwallMorrisonGenusZero r 1 = r 1`. -/
@[simp, grind =] theorem aspinwallMorrisonGenusZero_one (r : ℕ → ℚ) :
    aspinwallMorrisonGenusZero r 1 = r 1 := by simp [aspinwallMorrisonGenusZero]

/-- Genus-$0$ **Aspinwall–Morrison Möbius inverse**
`r(m) = ∑_{d ∣ m} μ(d) d⁻³ · R(m / d)` (vanishing at `m = 0`). -/
@[expose] def bpsFromGWGenusZero (R : ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℚ) * ((d : ℚ)⁻¹ ^ 3) * R (m / d)

/-- Definitional unfolding of `bpsFromGWGenusZero R m`. -/
theorem bpsFromGWGenusZero_def (R : ℕ → ℚ) (m : ℕ) :
    bpsFromGWGenusZero R m =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℚ) * ((d : ℚ)⁻¹ ^ 3) * R (m / d) := rfl

/-- At `m = 0`, `bpsFromGWGenusZero R 0 = 0`. -/
@[simp, grind =] theorem bpsFromGWGenusZero_zero (R : ℕ → ℚ) :
    bpsFromGWGenusZero R 0 = 0 := by simp [bpsFromGWGenusZero]

/-- At `m = 1`, `bpsFromGWGenusZero R 1 = R 1`. -/
@[simp, grind =] theorem bpsFromGWGenusZero_one (R : ℕ → ℚ) :
    bpsFromGWGenusZero R 1 = R 1 := by simp [bpsFromGWGenusZero]

private lemma cube_mul_aspinwallMorrison_eq_sum_divisors (r : ℕ → ℚ) (n : ℕ) :
    (n : ℚ) ^ 3 * aspinwallMorrisonGenusZero r n = ∑ k ∈ n.divisors, (k : ℚ) ^ 3 * r k := by
  rw [aspinwallMorrisonGenusZero_def, Finset.mul_sum,
    ← Nat.sum_divisorsAntidiagonal' (f := fun _ b ↦ (b : ℚ) ^ 3 * r b),
    Nat.sum_divisorsAntidiagonal (f := fun _ b ↦ (b : ℚ) ^ 3 * r b)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  have hmul : (d : ℚ) * ((n / d : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  rw [← hmul, mul_pow]; field_simp [hdQ]

private lemma cube_mul_bpsFromGW_eq_sum_antidiagonal (R : ℕ → ℚ) (n : ℕ) :
    (n : ℚ) ^ 3 * bpsFromGWGenusZero R n =
      ∑ x ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.moebius x.1 : ℚ) * ((x.2 : ℚ) ^ 3 * R x.2) := by
  rw [bpsFromGWGenusZero_def, Finset.mul_sum,
    Nat.sum_divisorsAntidiagonal (f := fun a b ↦
      (ArithmeticFunction.moebius a : ℚ) * ((b : ℚ) ^ 3 * R b))]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  have hmul : (d : ℚ) * ((n / d : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  rw [← hmul, mul_pow]; field_simp [hdQ]

/-- Right-inversion of `bpsFromGWGenusZero` by `aspinwallMorrisonGenusZero` for all `m ≠ 0`. -/
theorem aspinwallMorrisonGenusZero_bpsFromGWGenusZero (R : ℕ → ℚ) {m : ℕ} (hm : m ≠ 0) :
    aspinwallMorrisonGenusZero (bpsFromGWGenusZero R) m = R m := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun k ↦ (k : ℚ) ^ 3 * bpsFromGWGenusZero R k)
    (g := fun k ↦ (k : ℚ) ^ 3 * R k)).mpr
      (fun n _ ↦ (cube_mul_bpsFromGW_eq_sum_antidiagonal R n).symm)
  have hspec := hinv m (Nat.pos_of_ne_zero hm)
  rw [← cube_mul_aspinwallMorrison_eq_sum_divisors] at hspec
  exact mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hm)) hspec

/-- Left-inversion of `aspinwallMorrisonGenusZero` by `bpsFromGWGenusZero` for all `m ≠ 0`. -/
theorem bpsFromGWGenusZero_aspinwallMorrisonGenusZero (r : ℕ → ℚ) {m : ℕ} (hm : m ≠ 0) :
    bpsFromGWGenusZero (aspinwallMorrisonGenusZero r) m = r m := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun k ↦ (k : ℚ) ^ 3 * r k)
    (g := fun k ↦ (k : ℚ) ^ 3 * aspinwallMorrisonGenusZero r k)).mp
      (fun n _ ↦ (cube_mul_aspinwallMorrison_eq_sum_divisors r n).symm)
  have hspec := hinv m (Nat.pos_of_ne_zero hm)
  rw [← cube_mul_bpsFromGW_eq_sum_antidiagonal] at hspec
  exact mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hm)) hspec

/-- Universal genus-$0$ K3 BPS invariant table `r_{0, m, h} ∈ ℚ` extracted from reduced K3
Gromov–Witten invariants `R_{0, m, h}` via Aspinwall–Morrison Möbius inversion along primitive
divisibility rays (`0` unless `m ≥ 1` and `m² ∣ (h - 1)`). -/
@[expose] def k3BPSFromReducedGW (R : ℕ → ℤ → ℚ) (m : ℕ) (h : ℤ) : ℚ :=
  if m = 0 then 0
  else if ((m : ℤ) ^ 2 ∣ (h - 1)) then
    ∑ d ∈ m.divisors,
      (ArithmeticFunction.moebius d : ℚ) * ((d : ℚ)⁻¹ ^ 3) *
        R (m / d) (1 + (h - 1) / ((d : ℤ) ^ 2))
  else 0

/-- Definitional unfolding of `k3BPSFromReducedGW R m h`. -/
theorem k3BPSFromReducedGW_def (R : ℕ → ℤ → ℚ) (m : ℕ) (h : ℤ) :
    k3BPSFromReducedGW R m h =
      if m = 0 then 0
      else if ((m : ℤ) ^ 2 ∣ (h - 1)) then
        ∑ d ∈ m.divisors,
          (ArithmeticFunction.moebius d : ℚ) * ((d : ℚ)⁻¹ ^ 3) *
            R (m / d) (1 + (h - 1) / ((d : ℤ) ^ 2))
      else 0 := rfl

/-- At divisibility `m = 0`, `k3BPSFromReducedGW R 0 h = 0`. -/
@[simp, grind =] theorem k3BPSFromReducedGW_zero_left (R : ℕ → ℤ → ℚ) (h : ℤ) :
    k3BPSFromReducedGW R 0 h = 0 := rfl

/-- When `m² ∤ (h - 1)`, `k3BPSFromReducedGW R m h` vanishes. -/
theorem k3BPSFromReducedGW_of_not_sq_dvd (R : ℕ → ℤ → ℚ) {m : ℕ} {h : ℤ}
    (hndvd : ¬((m : ℤ) ^ 2 ∣ (h - 1))) : k3BPSFromReducedGW R m h = 0 := by
  simp [k3BPSFromReducedGW, hndvd]

/-- At primitive divisibility `m = 1`, `k3BPSFromReducedGW R 1 h = R 1 h`. -/
@[simp, grind =] theorem k3BPSFromReducedGW_one_left (R : ℕ → ℤ → ℚ) (h : ℤ) :
    k3BPSFromReducedGW R 1 h = R 1 h := by simp [k3BPSFromReducedGW]

/-- **Primitive-ray Aspinwall–Morrison Möbius inversion**: along `k ↦ 1 + k² (h₀ - 1)` (`m ≠ 0`),
`R m (1 + m² (h₀ - 1))` equals the `1 / d³` multiple-cover sum of `k3BPSFromReducedGW R`. -/
theorem reducedGW_eq_aspinwallMorrison_of_ray (R : ℕ → ℤ → ℚ) (h₀ : ℤ) {m : ℕ} (hm : m ≠ 0) :
    R m (1 + (m : ℤ) ^ 2 * (h₀ - 1)) =
      aspinwallMorrisonGenusZero
        (fun k ↦ k3BPSFromReducedGW R k (1 + (k : ℤ) ^ 2 * (h₀ - 1))) m := by
  let f : ℕ → ℚ := fun k ↦ if k = 0 then 0 else R k (1 + (k : ℤ) ^ 2 * (h₀ - 1))
  have hbps : ∀ k : ℕ,
      k3BPSFromReducedGW R k (1 + (k : ℤ) ^ 2 * (h₀ - 1)) = bpsFromGWGenusZero f k := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hdvd : (k : ℤ) ^ 2 ∣ (1 + (k : ℤ) ^ 2 * (h₀ - 1) - 1) := ⟨h₀ - 1, by ring⟩
      simp only [k3BPSFromReducedGW_def, hk, ↓reduceIte, hdvd, bpsFromGWGenusZero_def]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      obtain ⟨q, hkq⟩ := Nat.dvd_of_mem_divisors hd
      have hqd : k / d = q := by rw [hkq, Nat.mul_div_cancel_left q hd_pos]
      have hq_ne : k / d ≠ 0 := by
        intro h0; rw [hqd] at h0; subst h0; rw [mul_zero] at hkq; exact hk hkq
      have hdiv_eq : 1 + ((k : ℤ) ^ 2 * (h₀ - 1)) / ((d : ℤ) ^ 2) =
          1 + ((k / d : ℕ) : ℤ) ^ 2 * (h₀ - 1) := by
        rw [hqd, hkq]; push_cast
        have hnum : ((d : ℤ) * (q : ℤ)) ^ 2 * (h₀ - 1) =
            (d : ℤ) ^ 2 * ((q : ℤ) ^ 2 * (h₀ - 1)) := by ring
        rw [hnum, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd_pos.ne'))]
      rw [add_sub_cancel_left, hdiv_eq]; simp [f, hq_ne]
  have hgw : aspinwallMorrisonGenusZero
      (fun k ↦ k3BPSFromReducedGW R k (1 + (k : ℤ) ^ 2 * (h₀ - 1))) m =
      aspinwallMorrisonGenusZero (bpsFromGWGenusZero f) m := by
    simp only [aspinwallMorrisonGenusZero_def, hbps]
  rw [hgw, aspinwallMorrisonGenusZero_bpsFromGWGenusZero f hm]; simp [f, hm]

end ReducedGWMobiusInversion

section RefinedNLReconstruction

/-- Coordinate greatest common divisor `gcd(d) := gcd_{i ∈ ι} |d i| ∈ ℕ`. -/
@[expose] def tupleGcd {ι : Type*} [Fintype ι] (d : ι → ℤ) : ℕ :=
  Finset.univ.gcd fun i ↦ (d i).natAbs

/-- Definitional unfolding of `tupleGcd d` as `Finset.univ.gcd fun i ↦ (d i).natAbs`. -/
theorem tupleGcd_def {ι : Type*} [Fintype ι] (d : ι → ℤ) :
    tupleGcd d = Finset.univ.gcd fun i ↦ (d i).natAbs := rfl

/-- The zero tuple has `tupleGcd 0 = 0`. -/
@[simp, grind =] theorem tupleGcd_zero {ι : Type*} [Fintype ι] : tupleGcd (0 : ι → ℤ) = 0 :=
  Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl

/-- A natural number `m` divides `tupleGcd d` iff `(m : ℤ)` divides every coordinate `d i`. -/
@[grind =] theorem dvd_tupleGcd_iff {ι : Type*} [Fintype ι] {d : ι → ℤ} {m : ℕ} :
    m ∣ tupleGcd d ↔ ∀ i : ι, (m : ℤ) ∣ d i := by
  rw [tupleGcd_def, Finset.dvd_gcd_iff]
  exact ⟨fun h i ↦ Int.natCast_dvd.mpr (h i (Finset.mem_univ i)),
    fun h i _ ↦ Int.natCast_dvd.mp (h i)⟩

/-- Every nonzero integer tuple has strictly positive `tupleGcd`. -/
theorem tupleGcd_pos_of_ne_zero {ι : Type*} [Fintype ι] {d : ι → ℤ} (hd : d ≠ 0) :
    0 < tupleGcd d := by
  refine Nat.pos_of_ne_zero fun h0 ↦ hd (funext fun i ↦ ?_)
  exact zero_dvd_iff.mp ((dvd_tupleGcd_iff (d := d) (m := 0)).mp (h0 ▸ dvd_rfl) i)

/-- Dividing a tuple `d` by a positive divisor `k ∣ tupleGcd d` divides `tupleGcd d` by `k`. -/
theorem tupleGcd_ediv {ι : Type*} [Fintype ι] {d : ι → ℤ} {k : ℕ} (hk : 0 < k)
    (hdvd : k ∣ tupleGcd d) : tupleGcd (fun i ↦ d i / (k : ℤ)) = tupleGcd d / k := by
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_div_iff_mul_dvd hdvd, dvd_tupleGcd_iff]; intro i
    have hki : (k : ℤ) ∣ d i := dvd_tupleGcd_iff.mp hdvd i
    have hdi : (tupleGcd (fun j ↦ d j / (k : ℤ)) : ℤ) ∣ d i / (k : ℤ) :=
      dvd_tupleGcd_iff.mp dvd_rfl i
    rw [Nat.cast_mul, ← Int.mul_ediv_cancel' hki]
    exact mul_dvd_mul_left (k : ℤ) hdi
  · rw [dvd_tupleGcd_iff]; intro i
    have hki : (k : ℤ) ∣ d i := dvd_tupleGcd_iff.mp hdvd i
    have hall : (tupleGcd d : ℤ) ∣ d i := dvd_tupleGcd_iff.mp dvd_rfl i
    have hmul : (k : ℤ) * ((tupleGcd d / k : ℕ) : ℤ) = (tupleGcd d : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    rw [← hmul, ← Int.mul_ediv_cancel' hki] at hall
    exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hk.ne')).mp hall

/-- **Gram preimage divisibility** `div_G(d) ∈ ℕ` of a pairing tuple `d : ι → ℤ` with respect to an
integral Gram matrix `G : Matrix ι ι ℤ`: the coordinate gcd of `G⁻¹ d = (det G)⁻¹ adj(G) d` when
`G` is nondegenerate (`G.det ≠ 0`) and `G⁻¹ d ∈ ℤ^ι`, and `0` otherwise. -/
@[expose] def gramPreimageDivisibility {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (d : ι → ℤ) : ℕ :=
  if G.det ≠ 0 ∧ ∀ i : ι, G.det ∣ (G.adjugate.mulVec d) i then
    tupleGcd (fun i ↦ (G.adjugate.mulVec d) i / G.det)
  else 0

/-- Definitional unfolding of `gramPreimageDivisibility G d`. -/
theorem gramPreimageDivisibility_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (d : ι → ℤ) :
    gramPreimageDivisibility G d =
      if G.det ≠ 0 ∧ ∀ i : ι, G.det ∣ (G.adjugate.mulVec d) i then
        tupleGcd (fun i ↦ (G.adjugate.mulVec d) i / G.det)
      else 0 := rfl

/-- The zero pairing tuple has `gramPreimageDivisibility G 0 = 0`. -/
@[simp, grind =] theorem gramPreimageDivisibility_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) : gramPreimageDivisibility G (0 : ι → ℤ) = 0 := by
  rw [gramPreimageDivisibility_def]
  split_ifs
  · have hfun : (fun i : ι ↦ (G.adjugate.mulVec (0 : ι → ℤ)) i / G.det) = (0 : ι → ℤ) := by
      ext i; simp
    rw [hfun, tupleGcd_zero]
  · rfl

/-- If `d ≠ 0`, `G.det ≠ 0`, and `G.det ∣ (G.adjugate.mulVec d) i` for all `i`, then
`gramPreimageDivisibility G d` is strictly positive. -/
theorem gramPreimageDivisibility_pos_of_ne_zero_of_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) {d : ι → ℤ} (hd : d ≠ 0) (hdet : G.det ≠ 0)
    (hdvd : ∀ i : ι, G.det ∣ (G.adjugate.mulVec d) i) :
    0 < gramPreimageDivisibility G d := by
  rw [gramPreimageDivisibility_def, ite_eq_left ⟨hdet, hdvd⟩]
  refine tupleGcd_pos_of_ne_zero fun h0 ↦ hd ?_
  have hadj : G.adjugate.mulVec d = 0 := funext fun i ↦ by
    have hi : (G.adjugate.mulVec d) i / G.det = 0 := congrFun h0 i
    have hmul := Int.mul_ediv_cancel' (hdvd i)
    rw [hi, mul_zero] at hmul
    exact hmul.symm
  have hsmul : G.det • d = 0 := by
    calc
      G.det • d = (G.det • (1 : Matrix ι ι ℤ)).mulVec d := by simp
      _ = (G * G.adjugate).mulVec d := by rw [Matrix.mul_adjugate]
      _ = G.mulVec (G.adjugate.mulVec d) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hadj, Matrix.mulVec_zero]
  exact (smul_eq_zero.mp hsmul).resolve_left hdet

/-- For any unimodular Gram matrix (`IsUnit G.det`), `gramPreimageDivisibility G d = tupleGcd d`. -/
theorem gramPreimageDivisibility_eq_tupleGcd_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℤ} (hG : IsUnit G.det) (d : ι → ℤ) :
    gramPreimageDivisibility G d = tupleGcd d := by
  have hdet : G.det ≠ 0 := hG.ne_zero
  have hdvd : ∀ i : ι, G.det ∣ (G.adjugate.mulVec d) i := fun i ↦ hG.dvd
  rw [gramPreimageDivisibility_def, ite_eq_left ⟨hdet, hdvd⟩]
  let w : ι → ℤ := fun i ↦ (G.adjugate.mulVec d) i / G.det
  change tupleGcd w = tupleGcd d
  have hGw : G.mulVec w = d := by
    have hdet_w : G.det • w = G.adjugate.mulVec d := funext fun i ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, w]
      exact Int.mul_ediv_cancel' (hdvd i)
    have hsmul : G.det • G.mulVec w = G.det • d := by
      calc
        G.det • G.mulVec w = G.mulVec (G.det • w) := by rw [Matrix.mulVec_smul]
        _ = G.mulVec (G.adjugate.mulVec d) := by rw [hdet_w]
        _ = (G * G.adjugate).mulVec d := by rw [Matrix.mulVec_mulVec]
        _ = (G.det • (1 : Matrix ι ι ℤ)).mulVec d := by rw [Matrix.mul_adjugate]
        _ = G.det • d := by simp
    exact funext fun i ↦ mul_left_cancel₀ hdet (congrFun hsmul i)
  apply Nat.dvd_antisymm <;> rw [dvd_tupleGcd_iff]
  · intro i
    have hwi : ∀ j : ι, (tupleGcd w : ℤ) ∣ w j := dvd_tupleGcd_iff.mp dvd_rfl
    conv_rhs => rw [← hGw]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hwi j) (G i j)
  · intro i
    have hdi : ∀ j : ι, (tupleGcd d : ℤ) ∣ d j := dvd_tupleGcd_iff.mp dvd_rfl
    have hadj : (tupleGcd d : ℤ) ∣ (G.adjugate.mulVec d) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hdi j) (G.adjugate i j)
    have hunit : G.det * G.det = 1 := by
      rcases Int.isUnit_iff.mp hG with h1 | h1 <;> simp [h1]
    have hw_eq : w i = G.det * (G.adjugate.mulVec d) i := by
      have hmul : G.det * w i = G.det * (G.det * (G.adjugate.mulVec d) i) := by
        calc
          G.det * w i = (G.adjugate.mulVec d) i := Int.mul_ediv_cancel' (hdvd i)
          _ = (G.det * G.det) * (G.adjugate.mulVec d) i := by rw [hunit, one_mul]
          _ = G.det * (G.det * (G.adjugate.mulVec d) i) := by ring
      exact mul_left_cancel₀ hdet hmul
    change (tupleGcd d : ℤ) ∣ w i
    rw [hw_eq]
    exact dvd_mul_of_dvd_right hadj G.det

/-- **Quadratic rescaling of the bordered NL discriminant**:
`Δ_G(1 + m² (h' - 1), m • d') = m² · Δ_G(h', d')`. -/
theorem borderedNLDiscriminant_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (m h' : ℤ) (d' : ι → ℤ) :
    borderedNLDiscriminant G (1 + m ^ 2 * (h' - 1)) (m • d') =
      m ^ 2 * borderedNLDiscriminant G h' d' := by
  let D : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ :=
    Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℤ)) (fun _ ↦ m))
  have hmat : borderedNLMatrix G (1 + m ^ 2 * (h' - 1)) (m • d') =
      D * borderedNLMatrix G h' d' * D := by
    ext a b
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    cases a with
    | inl i =>
      cases b with
      | inl j => simp
      | inr u => cases u; simp [mul_comm]
    | inr u =>
      cases u
      cases b with
      | inl j => simp
      | inr v => cases v; simp; ring
  have hdetD : D.det = m := by simp [D, Matrix.det_diagonal]
  rw [borderedNLDiscriminant_def, borderedNLDiscriminant_def, hmat, Matrix.det_mul,
    Matrix.det_mul, hdetD]
  ring

private lemma borderedNLDiscriminant_ediv_pos_and_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) {h : ℤ} {d : ι → ℤ} {m : ℕ} (hm : 0 < m) (hdvd : m ∣ tupleGcd d)
    (hsq : (m : ℤ) ^ 2 ∣ (h - 1)) (hpos : 0 < borderedNLDiscriminant G h d) :
    0 < borderedNLDiscriminant G (1 + (h - 1) / ((m : ℤ) ^ 2)) (fun i ↦ d i / (m : ℤ)) ∧
      (1 < m →
        (borderedNLDiscriminant G (1 + (h - 1) / ((m : ℤ) ^ 2)) (fun i ↦ d i / (m : ℤ))).toNat <
          (borderedNLDiscriminant G h d).toNat) := by
  have hh : 1 + (m : ℤ) ^ 2 * (1 + (h - 1) / ((m : ℤ) ^ 2) - 1) = h := by
    rw [add_sub_cancel_left, Int.mul_ediv_cancel' hsq]; ring
  have hd : (m : ℤ) • (fun i ↦ d i / (m : ℤ)) = d := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; exact Int.mul_ediv_cancel' (dvd_tupleGcd_iff.mp hdvd i)
  have hscale := borderedNLDiscriminant_scale G (m : ℤ) (1 + (h - 1) / ((m : ℤ) ^ 2))
    (fun i ↦ d i / (m : ℤ))
  rw [hh, hd] at hscale
  set Δ' := borderedNLDiscriminant G (1 + (h - 1) / ((m : ℤ) ^ 2)) (fun i ↦ d i / (m : ℤ))
  have hm2_pos : (0 : ℤ) < (m : ℤ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hm)
  have hΔ' : 0 < Δ' := by nlinarith
  refine ⟨hΔ', fun hm1 ↦ ?_⟩
  have hm2 : (4 : ℤ) ≤ (m : ℤ) ^ 2 := by nlinarith
  have hlt : Δ' < borderedNLDiscriminant G h d := by nlinarith
  omega

/-- Recursive reconstruction of the **primitive** Noether–Lefschetz numbers `NL_{1, h, d}` from
unrefined numbers `uNL h d` by strong recursion on `(Δ_G(h, d)).toNat`. At `Δ_G(h, d) = 0`
(`d ≠ 0`), any integral class with pairing `d` is `G⁻¹ d` with divisibility
`gramPreimageDivisibility G d`, so `NL_{1, h, d} = if gramPreimageDivisibility G d = 1 then uNL h d
else 0`. -/
@[expose] noncomputable def primitiveNLFromUnrefined {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (uNL : ℤ → (ι → ℤ) → ℤ) (h : ℤ) (d : ι → ℤ) : ℤ :=
  if _hd : d = 0 then 0
  else if _hneg : borderedNLDiscriminant G h d < 0 then 0
  else if _hzero : borderedNLDiscriminant G h d = 0 then
    if gramPreimageDivisibility G d = 1 then uNL h d else 0
  else
    uNL h d -
      ∑ m ∈ (tupleGcd d).divisors.erase 1,
        if hm : m ∈ (tupleGcd d).divisors.erase 1 ∧ (m : ℤ) ^ 2 ∣ (h - 1) then
          primitiveNLFromUnrefined G uNL (1 + (h - 1) / ((m : ℤ) ^ 2)) (fun i ↦ d i / (m : ℤ))
        else 0
termination_by (borderedNLDiscriminant G h d).toNat
decreasing_by
  have hm_mem := Finset.mem_of_mem_erase hm.1
  have hm_ne1 := (Finset.mem_erase.mp hm.1).1
  have hm_pos := Nat.pos_of_mem_divisors hm_mem
  exact (borderedNLDiscriminant_ediv_pos_and_lt G hm_pos (Nat.dvd_of_mem_divisors hm_mem)
    hm.2 (by omega)).2 (by omega)

/-- At degree `d = 0`, `primitiveNLFromUnrefined G uNL h 0 = 0`. -/
@[simp, grind =] theorem primitiveNLFromUnrefined_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (uNL : ℤ → (ι → ℤ) → ℤ) (h : ℤ) :
    primitiveNLFromUnrefined G uNL h 0 = 0 := by
  rw [primitiveNLFromUnrefined, dite_eq_left rfl]

/-- For `d ≠ 0` and `Δ_G(h, d) = 0`, `primitiveNLFromUnrefined G uNL h d` equals
`if gramPreimageDivisibility G d = 1 then uNL h d else 0`. -/
theorem primitiveNLFromUnrefined_of_borderedNLDiscriminant_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (G : Matrix ι ι ℤ) (uNL : ℤ → (ι → ℤ) → ℤ) {h : ℤ} {d : ι → ℤ}
    (hd : d ≠ 0) (hzero : borderedNLDiscriminant G h d = 0) :
    primitiveNLFromUnrefined G uNL h d =
      if gramPreimageDivisibility G d = 1 then uNL h d else 0 := by
  rw [primitiveNLFromUnrefined, dite_eq_right hd, dite_eq_right (not_lt.mpr hzero.ge),
    dite_eq_left hzero]

/-- For a unimodular Gram matrix (`IsUnit G.det`), `d ≠ 0`, and `Δ_G(h, d) = 0`,
`primitiveNLFromUnrefined G uNL h d` equals `if tupleGcd d = 1 then uNL h d else 0`. -/
theorem primitiveNLFromUnrefined_of_borderedNLDiscriminant_eq_zero_of_isUnit {ι : Type*}
    [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℤ} (hG : IsUnit G.det)
    (uNL : ℤ → (ι → ℤ) → ℤ) {h : ℤ} {d : ι → ℤ}
    (hd : d ≠ 0) (hzero : borderedNLDiscriminant G h d = 0) :
    primitiveNLFromUnrefined G uNL h d = if tupleGcd d = 1 then uNL h d else 0 := by
  rw [primitiveNLFromUnrefined_of_borderedNLDiscriminant_eq_zero G uNL hd hzero,
    gramPreimageDivisibility_eq_tupleGcd_of_isUnit hG d]

/-- Recursive reconstruction of the **refined Noether–Lefschetz numbers** `NL_{m, h, d}` from
unrefined numbers `uNL h d` for a Gram matrix `G`. At `Δ_G(h, d) = 0` (`d ≠ 0`, `m ≠ 0`), any
integral class with pairing `d` is `G⁻¹ d` with divisibility `gramPreimageDivisibility G d`, so
`NL_{m, h, d} = if m = gramPreimageDivisibility G d then uNL h d else 0`. -/
@[expose] noncomputable def refinedNLFromUnrefined {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (uNL : ℤ → (ι → ℤ) → ℤ) (m : ℕ) (h : ℤ) (d : ι → ℤ) : ℤ :=
  if d = 0 ∨ m = 0 then 0
  else if borderedNLDiscriminant G h d < 0 then 0
  else if borderedNLDiscriminant G h d = 0 then
    if m = gramPreimageDivisibility G d then uNL h d else 0
  else if ¬(m ∣ tupleGcd d ∧ (m : ℤ) ^ 2 ∣ (h - 1)) then 0
  else primitiveNLFromUnrefined G uNL (1 + (h - 1) / ((m : ℤ) ^ 2)) (fun i ↦ d i / (m : ℤ))

/-- Definitional unfolding of `refinedNLFromUnrefined G uNL m h d`. -/
theorem refinedNLFromUnrefined_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (uNL : ℤ → (ι → ℤ) → ℤ) (m : ℕ) (h : ℤ) (d : ι → ℤ) :
    refinedNLFromUnrefined G uNL m h d =
      if d = 0 ∨ m = 0 then 0
      else if borderedNLDiscriminant G h d < 0 then 0
      else if borderedNLDiscriminant G h d = 0 then
        if m = gramPreimageDivisibility G d then uNL h d else 0
      else if ¬(m ∣ tupleGcd d ∧ (m : ℤ) ^ 2 ∣ (h - 1)) then 0
      else primitiveNLFromUnrefined G uNL (1 + (h - 1) / ((m : ℤ) ^ 2))
        (fun i ↦ d i / (m : ℤ)) := rfl

/-- At divisibility `m = 0`, `refinedNLFromUnrefined G uNL 0 h d = 0`. -/
@[simp, grind =] theorem refinedNLFromUnrefined_zero_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (uNL : ℤ → (ι → ℤ) → ℤ) (h : ℤ) (d : ι → ℤ) :
    refinedNLFromUnrefined G uNL 0 h d = 0 := by simp [refinedNLFromUnrefined]

/-- At degree `d = 0`, `refinedNLFromUnrefined G uNL m h 0 = 0`. -/
@[simp, grind =] theorem refinedNLFromUnrefined_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (uNL : ℤ → (ι → ℤ) → ℤ) (m : ℕ) (h : ℤ) :
    refinedNLFromUnrefined G uNL m h 0 = 0 := by simp [refinedNLFromUnrefined]

/-- For `d ≠ 0` and `Δ_G(h, d) = 0`, `refinedNLFromUnrefined G uNL m h d` equals
`if m ≠ 0 ∧ m = gramPreimageDivisibility G d then uNL h d else 0`. -/
theorem refinedNLFromUnrefined_of_borderedNLDiscriminant_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (G : Matrix ι ι ℤ) (uNL : ℤ → (ι → ℤ) → ℤ) (m : ℕ) {h : ℤ} {d : ι → ℤ}
    (hd : d ≠ 0) (hzero : borderedNLDiscriminant G h d = 0) :
    refinedNLFromUnrefined G uNL m h d =
      if m ≠ 0 ∧ m = gramPreimageDivisibility G d then uNL h d else 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [refinedNLFromUnrefined_zero_left]
  · rw [refinedNLFromUnrefined_def, ite_eq_right (by simp [hd, hm0] : ¬(d = 0 ∨ m = 0)),
      ite_eq_right (not_lt.mpr hzero.ge), ite_eq_left hzero]
    simp [hm0]

/-- For a unimodular Gram matrix (`IsUnit G.det`), `d ≠ 0`, and `Δ_G(h, d) = 0`,
`refinedNLFromUnrefined G uNL m h d` equals `if m = tupleGcd d then uNL h d else 0`. -/
theorem refinedNLFromUnrefined_of_borderedNLDiscriminant_eq_zero_of_isUnit {ι : Type*} [Fintype ι]
    [DecidableEq ι] {G : Matrix ι ι ℤ} (hG : IsUnit G.det) (uNL : ℤ → (ι → ℤ) → ℤ) (m : ℕ)
    {h : ℤ} {d : ι → ℤ} (hd : d ≠ 0) (hzero : borderedNLDiscriminant G h d = 0) :
    refinedNLFromUnrefined G uNL m h d = if m = tupleGcd d then uNL h d else 0 := by
  rw [refinedNLFromUnrefined_of_borderedNLDiscriminant_eq_zero G uNL m hd hzero,
    gramPreimageDivisibility_eq_tupleGcd_of_isUnit hG d]
  have hne : tupleGcd d ≠ 0 := (tupleGcd_pos_of_ne_zero hd).ne'
  by_cases hm : m = tupleGcd d
  · subst hm; simp [hne]
  · simp [hm]

/-- For `d ≠ 0` and `0 ≤ Δ_G(h, d)`, `refinedNLFromUnrefined G uNL 1 h d` equals
`primitiveNLFromUnrefined G uNL h d`. -/
theorem refinedNLFromUnrefined_one_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (uNL : ℤ → (ι → ℤ) → ℤ) {h : ℤ} {d : ι → ℤ} (hd : d ≠ 0)
    (hnonneg : 0 ≤ borderedNLDiscriminant G h d) :
    refinedNLFromUnrefined G uNL 1 h d = primitiveNLFromUnrefined G uNL h d := by
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · rw [refinedNLFromUnrefined_of_borderedNLDiscriminant_eq_zero G uNL 1 hd hzero.symm,
      primitiveNLFromUnrefined_of_borderedNLDiscriminant_eq_zero G uNL hd hzero.symm]
    simp [eq_comm]
  · rw [refinedNLFromUnrefined_def, ite_eq_right (by simp [hd] : ¬(d = 0 ∨ (1 : ℕ) = 0)),
      ite_eq_right (not_lt.mpr hpos.le), ite_eq_right hpos.ne',
      ite_eq_right (by simp : ¬¬(1 ∣ tupleGcd d ∧ ((1 : ℕ) : ℤ) ^ 2 ∣ (h - 1)))]
    simp

/-- For `d ≠ 0` and `Δ_G(h, d) > 0`, `refinedNLFromUnrefined G uNL 1 h d` equals
`primitiveNLFromUnrefined G uNL h d`. -/
theorem refinedNLFromUnrefined_one_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (uNL : ℤ → (ι → ℤ) → ℤ) {h : ℤ} {d : ι → ℤ} (hd : d ≠ 0)
    (hpos : 0 < borderedNLDiscriminant G h d) :
    refinedNLFromUnrefined G uNL 1 h d = primitiveNLFromUnrefined G uNL h d :=
  refinedNLFromUnrefined_one_of_nonneg G uNL hd hpos.le

private lemma ediv_tuple_ne_zero {ι : Type*} [Fintype ι] {d : ι → ℤ} {m : ℕ}
    (hd : d ≠ 0) (hdvd : m ∣ tupleGcd d) : (fun i ↦ d i / (m : ℤ)) ≠ 0 := fun h0 ↦
  hd (funext fun i ↦ by
    have hi := Int.mul_ediv_cancel' (dvd_tupleGcd_iff.mp hdvd i)
    have hdi : d i / (m : ℤ) = 0 := congrFun h0 i
    simpa [hdi] using hi.symm)

/-- **Uniqueness of refined Noether–Lefschetz reconstruction**: any refined system `rNL` satisfying
the vanishing, `Δ_G = 0` Gram-preimage divisibility boundary condition, and `Δ_G > 0`
divisibility, rescaling, and unrefined-sum relations agrees on every `d ≠ 0` with
`refinedNLFromUnrefined G uNL`. -/
theorem eq_refinedNLFromUnrefined {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (uNL : ℤ → (ι → ℤ) → ℤ) (rNL : ℕ → ℤ → (ι → ℤ) → ℤ)
    (hzero_m : ∀ h d, d ≠ 0 → rNL 0 h d = 0)
    (hneg : ∀ m h d, d ≠ 0 → borderedNLDiscriminant G h d < 0 → rNL m h d = 0)
    (hzero_disc : ∀ m h d, d ≠ 0 → borderedNLDiscriminant G h d = 0 →
      rNL m h d = if m ≠ 0 ∧ m = gramPreimageDivisibility G d then uNL h d else 0)
    (hndvd : ∀ m h d, d ≠ 0 → 0 < borderedNLDiscriminant G h d →
      ¬(m ∣ tupleGcd d) → rNL m h d = 0)
    (hnsq : ∀ (m : ℕ) h d, d ≠ 0 → 0 < borderedNLDiscriminant G h d →
      ¬((m : ℤ) ^ 2 ∣ (h - 1)) → rNL m h d = 0)
    (hscale : ∀ m h h' d, d ≠ 0 → 0 < borderedNLDiscriminant G h d →
      0 < m → m ∣ tupleGcd d → h - 1 = (m : ℤ) ^ 2 * (h' - 1) →
      rNL m h d = rNL 1 h' (fun i ↦ d i / (m : ℤ)))
    (hsum : ∀ h d, d ≠ 0 → 0 < borderedNLDiscriminant G h d →
      uNL h d = ∑ m ∈ (tupleGcd d).divisors, rNL m h d) :
    ∀ (m : ℕ) (h : ℤ) {d : ι → ℤ}, d ≠ 0 → rNL m h d = refinedNLFromUnrefined G uNL m h d := by
  have hprim : ∀ (N : ℕ) (h : ℤ) (d : ι → ℤ),
      d ≠ 0 → 0 < borderedNLDiscriminant G h d → (borderedNLDiscriminant G h d).toNat = N →
        rNL 1 h d = primitiveNLFromUnrefined G uNL h d := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro h d hd hpos hN
      rw [primitiveNLFromUnrefined, dite_eq_right hd, dite_eq_right (not_lt.mpr hpos.le),
        dite_eq_right hpos.ne']
      have h1mem : 1 ∈ (tupleGcd d).divisors :=
        Nat.mem_divisors.mpr ⟨one_dvd _, (tupleGcd_pos_of_ne_zero hd).ne'⟩
      have hu := hsum h d hd hpos
      rw [← Finset.add_sum_erase _ _ h1mem] at hu
      have htail : ∑ m ∈ (tupleGcd d).divisors.erase 1, rNL m h d =
          ∑ m ∈ (tupleGcd d).divisors.erase 1,
            if hm : m ∈ (tupleGcd d).divisors.erase 1 ∧ (m : ℤ) ^ 2 ∣ (h - 1) then
              primitiveNLFromUnrefined G uNL (1 + (h - 1) / ((m : ℤ) ^ 2)) (fun i ↦ d i / (m : ℤ))
            else 0 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_mem := Finset.mem_of_mem_erase hm
        have hm_ne1 := (Finset.mem_erase.mp hm).1
        have hm_pos := Nat.pos_of_mem_divisors hm_mem
        have hm_dvd := Nat.dvd_of_mem_divisors hm_mem
        by_cases hsq : (m : ℤ) ^ 2 ∣ (h - 1)
        · rw [dite_eq_left ⟨hm, hsq⟩]
          set h' := 1 + (h - 1) / ((m : ℤ) ^ 2)
          have hh' : h - 1 = (m : ℤ) ^ 2 * (h' - 1) := by
            simp only [h', add_sub_cancel_left]; exact (Int.mul_ediv_cancel' hsq).symm
          obtain ⟨hΔ'_pos, hlt⟩ := borderedNLDiscriminant_ediv_pos_and_lt G hm_pos hm_dvd hsq hpos
          rw [hscale m h h' d hd hpos hm_pos hm_dvd hh']
          exact ih _ (hN ▸ hlt (by omega)) h' _ (ediv_tuple_ne_zero hd hm_dvd) hΔ'_pos rfl
        · rw [dite_eq_right fun h' ↦ hsq h'.2]; exact hnsq m h d hd hpos hsq
      rw [htail] at hu; linarith
  intro m h d hd
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [refinedNLFromUnrefined_zero_left, hzero_m h d hd]
  · rcases lt_trichotomy (borderedNLDiscriminant G h d) 0 with hlt | heq | hgt
    · rw [refinedNLFromUnrefined_def, ite_eq_right (by simp [hd, hm0] : ¬(d = 0 ∨ m = 0)),
        ite_eq_left hlt]
      exact hneg m h d hd hlt
    · rw [refinedNLFromUnrefined_of_borderedNLDiscriminant_eq_zero G uNL m hd heq]
      exact hzero_disc m h d hd heq
    · rw [refinedNLFromUnrefined_def, ite_eq_right (by simp [hd, hm0] : ¬(d = 0 ∨ m = 0)),
        ite_eq_right (not_lt.mpr hgt.le), ite_eq_right hgt.ne']
      by_cases hdiv : m ∣ tupleGcd d ∧ (m : ℤ) ^ 2 ∣ (h - 1)
      · rw [ite_eq_right (not_not.mpr hdiv)]
        set h' := 1 + (h - 1) / ((m : ℤ) ^ 2)
        have hh' : h - 1 = (m : ℤ) ^ 2 * (h' - 1) := by
          simp only [h', add_sub_cancel_left]; exact (Int.mul_ediv_cancel' hdiv.2).symm
        have hm_pos := Nat.pos_of_ne_zero hm0
        obtain ⟨hΔ'_pos, _⟩ := borderedNLDiscriminant_ediv_pos_and_lt G hm_pos hdiv.1 hdiv.2 hgt
        rw [hscale m h h' d hd hgt hm_pos hdiv.1 hh']
        exact hprim _ h' _ (ediv_tuple_ne_zero hd hdiv.1) hΔ'_pos rfl
      · rw [ite_eq_left hdiv]
        by_cases hm_dvd : m ∣ tupleGcd d
        · exact hnsq m h d hd hgt fun hsq ↦ hdiv ⟨hm_dvd, hsq⟩
        · exact hndvd m h d hd hgt hm_dvd

/-- **Uniqueness of refined Noether–Lefschetz reconstruction (unimodular specialization)**:
when `IsUnit G.det`, the `Δ_G = 0` boundary condition reduces to `if m = tupleGcd d then uNL h d
else 0`. -/
theorem eq_refinedNLFromUnrefined_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℤ} (hG : IsUnit G.det) (uNL : ℤ → (ι → ℤ) → ℤ) (rNL : ℕ → ℤ → (ι → ℤ) → ℤ)
    (hzero_m : ∀ h d, d ≠ 0 → rNL 0 h d = 0)
    (hneg : ∀ m h d, d ≠ 0 → borderedNLDiscriminant G h d < 0 → rNL m h d = 0)
    (hzero_disc : ∀ m h d, d ≠ 0 → borderedNLDiscriminant G h d = 0 →
      rNL m h d = if m = tupleGcd d then uNL h d else 0)
    (hndvd : ∀ m h d, d ≠ 0 → 0 < borderedNLDiscriminant G h d →
      ¬(m ∣ tupleGcd d) → rNL m h d = 0)
    (hnsq : ∀ (m : ℕ) h d, d ≠ 0 → 0 < borderedNLDiscriminant G h d →
      ¬((m : ℤ) ^ 2 ∣ (h - 1)) → rNL m h d = 0)
    (hscale : ∀ m h h' d, d ≠ 0 → 0 < borderedNLDiscriminant G h d →
      0 < m → m ∣ tupleGcd d → h - 1 = (m : ℤ) ^ 2 * (h' - 1) →
      rNL m h d = rNL 1 h' (fun i ↦ d i / (m : ℤ)))
    (hsum : ∀ h d, d ≠ 0 → 0 < borderedNLDiscriminant G h d →
      uNL h d = ∑ m ∈ (tupleGcd d).divisors, rNL m h d) :
    ∀ (m : ℕ) (h : ℤ) {d : ι → ℤ}, d ≠ 0 → rNL m h d = refinedNLFromUnrefined G uNL m h d := by
  refine eq_refinedNLFromUnrefined G uNL rNL hzero_m hneg ?_ hndvd hnsq hscale hsum
  intro m h d hd hzero
  rw [hzero_disc m h d hd hzero, gramPreimageDivisibility_eq_tupleGcd_of_isUnit hG d]
  have hne : tupleGcd d ≠ 0 := (tupleGcd_pos_of_ne_zero hd).ne'
  by_cases hm : m = tupleGcd d
  · subst hm; simp [hne]
  · simp [hm]

end RefinedNLReconstruction

section DivisibilityNLWitnesses

-- Concrete evaluation on `ℤ × ℤ`: `intrinsicDivisibility (2, 4) = 2` and `(1, 2) = 1`.
example :
    intrinsicDivisibility ((2 : ℤ), (4 : ℤ)) = 2 ∧
      intrinsicDivisibility ((1 : ℤ), (2 : ℤ)) = 1 := by
  have h12 : intrinsicDivisibility ((1 : ℤ), (2 : ℤ)) = 1 := by
    have hdvd : (intrinsicDivisibility ((1 : ℤ), (2 : ℤ)) : ℤ) ∣
        LinearMap.fst ℤ ℤ ℤ ((1 : ℤ), (2 : ℤ)) :=
      (dvd_intrinsicDivisibility_iff ((1 : ℤ), (2 : ℤ)) _).mp dvd_rfl (LinearMap.fst ℤ ℤ ℤ)
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hdvd))
  have h24 : ((2 : ℤ), (4 : ℤ)) = (2 : ℕ) • ((1 : ℤ), (2 : ℤ)) := by ext <;> norm_num
  exact ⟨by rw [h24, intrinsicDivisibility_nsmul, h12, mul_one], h12⟩

-- Concrete evaluation at `m = 2` for genus-$0$ Aspinwall–Morrison summation and Möbius inversion.
example :
    let r : ℕ → ℚ := fun k ↦ if k = 1 then 8 else if k = 2 then 3 else 0
    let R : ℕ → ℚ := fun k ↦ if k = 1 then 8 else if k = 2 then 4 else 0
    aspinwallMorrisonGenusZero r 2 = 4 ∧
      bpsFromGWGenusZero R 2 = 3 ∧
      bpsFromGWGenusZero (aspinwallMorrisonGenusZero r) 2 = 3 := by
  intro r R
  have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [aspinwallMorrisonGenusZero_def, hdiv2]
    norm_num [r]
  · rw [bpsFromGWGenusZero_def, hdiv2]
    norm_num [R, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  · rw [bpsFromGWGenusZero_aspinwallMorrisonGenusZero r (by decide)]
    norm_num [r]

-- Concrete evaluation of `refinedNLFromUnrefined` on `hyperbolicPlaneGram` at `d = ![2, 2]`,
-- `h = 1`.
example :
    let uNL : ℤ → (Fin 2 → ℤ) → ℤ :=
      fun h d ↦ if h = 1 ∧ d = ![1, 1] then 5 else if h = 1 ∧ d = ![2, 2] then 12 else 0
    refinedNLFromUnrefined hyperbolicPlaneGram uNL 2 1 ![2, 2] = 5 ∧
      refinedNLFromUnrefined hyperbolicPlaneGram uNL 1 1 ![2, 2] = 7 := by
  intro uNL
  have hgcd1 : tupleGcd (![1, 1] : Fin 2 → ℤ) = 1 := by
    apply Nat.eq_one_of_dvd_one
    have h0 := (dvd_tupleGcd_iff (d := (![1, 1] : Fin 2 → ℤ))).mp dvd_rfl (0 : Fin 2)
    exact Int.natCast_dvd_natCast.mp (by simpa using h0)
  have hgcd2 : tupleGcd (![2, 2] : Fin 2 → ℤ) = 2 := by
    apply Nat.dvd_antisymm
    · have h0 := (dvd_tupleGcd_iff (d := (![2, 2] : Fin 2 → ℤ))).mp dvd_rfl (0 : Fin 2)
      exact Int.natCast_dvd_natCast.mp (by simpa using h0)
    · exact dvd_tupleGcd_iff.mpr fun i ↦ by fin_cases i <;> decide
  have hne1 : (![1, 1] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  have hne2 : (![2, 2] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  have hdisc1 : borderedNLDiscriminant hyperbolicPlaneGram 1 ![1, 1] = 2 := by
    rw [borderedNLDiscriminant_hyperbolicPlaneGram]; decide
  have hdisc2 : borderedNLDiscriminant hyperbolicPlaneGram 1 ![2, 2] = 8 := by
    rw [borderedNLDiscriminant_hyperbolicPlaneGram]; decide
  have hdiv_vec : (fun i : Fin 2 ↦ (![2, 2] : Fin 2 → ℤ) i / ((2 : ℕ) : ℤ)) = ![1, 1] := by
    ext i; fin_cases i <;> decide
  have hprim1 : primitiveNLFromUnrefined hyperbolicPlaneGram uNL 1 ![1, 1] = 5 := by
    rw [primitiveNLFromUnrefined, dite_eq_right hne1, dite_eq_right (by omega),
      dite_eq_right (by omega), hgcd1]
    simp [uNL]
  have hprim2 : primitiveNLFromUnrefined hyperbolicPlaneGram uNL 1 ![2, 2] = 7 := by
    rw [primitiveNLFromUnrefined, dite_eq_right hne2, dite_eq_right (by omega),
      dite_eq_right (by omega), hgcd2]
    have herase : (2 : ℕ).divisors.erase 1 = {2} := by decide
    have hmem2 : (2 : ℕ) ∈ ({2} : Finset ℕ) ∧ ((2 : ℕ) : ℤ) ^ 2 ∣ ((1 : ℤ) - 1) :=
      ⟨by simp, by simp⟩
    rw [herase, Finset.sum_singleton, dite_eq_left hmem2]
    have hsub : (1 : ℤ) + (1 - 1) / ((2 : ℕ) : ℤ) ^ 2 = 1 := by norm_num
    rw [hsub, hdiv_vec, hprim1]
    have h12 : (![2, 2] : Fin 2 → ℤ) ≠ ![1, 1] := fun h ↦ by
      have h0 := congrFun h 0; simp at h0
    simp [uNL, h12]
  refine ⟨?_, ?_⟩
  · rw [refinedNLFromUnrefined_def, ite_eq_right (by simp [hne2]),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by rw [hgcd2]; simp)]
    have hsub : (1 : ℤ) + (1 - 1) / ((2 : ℕ) : ℤ) ^ 2 = 1 := by norm_num
    rw [hsub, hdiv_vec, hprim1]
  · rw [refinedNLFromUnrefined_one_of_pos _ _ hne2 (by omega), hprim2]

-- Zero-discriminant evaluation of `refinedNLFromUnrefined` on `hyperbolicPlaneGram` at
-- `d = ![2, 2]`, `h = 5` (`Δ_U(5, ![2, 2]) = 0`).
example (uNL : ℤ → (Fin 2 → ℤ) → ℤ) :
    borderedNLDiscriminant hyperbolicPlaneGram 5 ![2, 2] = 0 ∧
      refinedNLFromUnrefined hyperbolicPlaneGram uNL 2 5 ![2, 2] = uNL 5 ![2, 2] ∧
      refinedNLFromUnrefined hyperbolicPlaneGram uNL 1 5 ![2, 2] = 0 := by
  have hdisc : borderedNLDiscriminant hyperbolicPlaneGram 5 ![2, 2] = 0 := by
    rw [borderedNLDiscriminant_hyperbolicPlaneGram]; decide
  have hne : (![2, 2] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  have hunit : IsUnit hyperbolicPlaneGram.det := by
    rw [Matrix.det_fin_two]; decide
  have hgcd : tupleGcd (![2, 2] : Fin 2 → ℤ) = 2 := by
    apply Nat.dvd_antisymm
    · have h0 := (dvd_tupleGcd_iff (d := (![2, 2] : Fin 2 → ℤ))).mp dvd_rfl (0 : Fin 2)
      exact Int.natCast_dvd_natCast.mp (by simpa using h0)
    · exact dvd_tupleGcd_iff.mpr fun i ↦ by fin_cases i <;> decide
  refine ⟨hdisc, ?_, ?_⟩
  · rw [refinedNLFromUnrefined_of_borderedNLDiscriminant_eq_zero_of_isUnit hunit _ 2 hne hdisc,
      hgcd]
    simp
  · rw [refinedNLFromUnrefined_of_borderedNLDiscriminant_eq_zero_of_isUnit hunit _ 1 hne hdisc,
      hgcd]
    simp

-- Rank-1 degree-`2l` non-unimodular separation at `Δ_G = 0`: `G = ![![2 * l]]` (`1 < l`) gives
-- `gramPreimageDivisibility G ![2 * l] = 1` whereas `tupleGcd ![2 * l] = 2 * l > 1`.
example (l : ℕ) (hl : 1 < l) (uNL : ℤ → (Fin 1 → ℤ) → ℤ) :
    let G : Matrix (Fin 1) (Fin 1) ℤ := ![![2 * (l : ℤ)]]
    let d : Fin 1 → ℤ := ![2 * (l : ℤ)]
    gramPreimageDivisibility G d = 1 ∧
      refinedNLFromUnrefined G uNL 1 ((l : ℤ) + 1) d = uNL ((l : ℤ) + 1) d ∧
      refinedNLFromUnrefined G uNL (2 * l) ((l : ℤ) + 1) d = 0 ∧
      primitiveNLFromUnrefined G uNL ((l : ℤ) + 1) d = uNL ((l : ℤ) + 1) d := by
  intro G d
  have hdet_eq : G.det = 2 * (l : ℤ) := by rw [Matrix.det_fin_one]; rfl
  have hdet_ne : G.det ≠ 0 := by rw [hdet_eq]; omega
  have hadj_eq : G.adjugate.mulVec d = d := by
    rw [Matrix.adjugate_fin_one, Matrix.one_mulVec]
  have hdvd : ∀ i : Fin 1, G.det ∣ (G.adjugate.mulVec d) i := fun i ↦ by
    fin_cases i
    rw [hadj_eq, hdet_eq]
    exact dvd_rfl
  have hquot : (fun i : Fin 1 ↦ (G.adjugate.mulVec d) i / G.det) = ![1] := by
    ext i
    fin_cases i
    rw [hadj_eq, hdet_eq]
    exact Int.ediv_self (by omega : 2 * (l : ℤ) ≠ 0)
  have hgcd_one : tupleGcd (![1] : Fin 1 → ℤ) = 1 := by
    apply Nat.eq_one_of_dvd_one
    have h0 := (dvd_tupleGcd_iff (d := (![1] : Fin 1 → ℤ))).mp dvd_rfl (0 : Fin 1)
    exact Int.natCast_dvd_natCast.mp (by simpa using h0)
  have hpre : gramPreimageDivisibility G d = 1 := by
    rw [gramPreimageDivisibility_def, ite_eq_left ⟨hdet_ne, hdvd⟩, hquot, hgcd_one]
  have hdisc : borderedNLDiscriminant G ((l : ℤ) + 1) d = 0 := by
    rw [borderedNLDiscriminant_eq_adjugate, latticePolarizedDiscriminant_def, Fintype.card_fin,
      hadj_eq, hdet_eq]
    simp only [Nat.add_one_sub_one, pow_zero, one_mul, dotProduct, Fin.sum_univ_one]
    simp only [d, Matrix.cons_val_zero]
    ring
  have hd_ne : d ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [d] at h0
    omega
  refine ⟨hpre, ?_, ?_, ?_⟩
  · rw [refinedNLFromUnrefined_of_borderedNLDiscriminant_eq_zero G uNL 1 hd_ne hdisc, hpre]
    simp
  · rw [refinedNLFromUnrefined_of_borderedNLDiscriminant_eq_zero G uNL (2 * l) hd_ne hdisc, hpre]
    have hne1 : 2 * l ≠ 1 := by omega
    simp [hne1]
  · rw [primitiveNLFromUnrefined_of_borderedNLDiscriminant_eq_zero G uNL hd_ne hdisc, hpre]
    simp

end DivisibilityNLWitnesses

end PaperLib.AlgebraicGeometry
