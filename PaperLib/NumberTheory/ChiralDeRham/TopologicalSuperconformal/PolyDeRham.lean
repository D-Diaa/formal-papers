module

public import PaperLib.NumberTheory.ChiralDeRham.TopologicalSuperconformal.Homotopy

/-!
# Polynomial de Rham Witnesses for Conformal Homotopy Pairs

This module constructs explicit positive and negative witnesses for
`Superalgebra.IsConformalHomotopyPair` and the MSV weight-zero cohomology isomorphism on the
polynomial de Rham complex `R[t] ⊕ R[t] dt`, modeled concretely as `(ℕ →₀ R) × (ℕ →₀ R)`:

1. **Polynomial de Rham conformal homotopy complex (`PolyDeRhamWitnesses`)**: conformal-weight
   grading `polyDeRhamGrading R` with internal `DirectSum.Decomposition`, polynomial exterior
   derivative `polyDeRhamD R`, Euler interior contraction `polyDeRhamG₀ R`, positive instance
   `instIsConformalHomotopyPairPolyDeRham`, vanishing of the weight-`0` differential, and canonical
   identification `polyDeRhamWeightZeroEquiv : polyDeRhamGrading R 0 ≃ₗ[R] R`.
2. **Rational cohomology and negative witnesses (`RatPolyDeRhamWitnesses`)**: explicit `ℚ`-linear
   cohomology equivalences `polyDeRhamWeightZeroCohomologyEquiv` and `polyDeRhamCohomologyEquiv`
   identifying both weight-`0` and global cohomology with `ℚ`, `[Nontrivial]` cohomology instances,
   positive-weight acyclicity `polyDeRham_exact_succ`, and the negative witness
   `not_isConformalHomotopyPair_zero_polyDeRhamGrading`.

## Main declarations

- `Superalgebra.polyDeRhamGrading`, `Superalgebra.instDecompositionPolyDeRhamGrading`,
  `Superalgebra.polyDeRhamD`, `Superalgebra.polyDeRhamG₀`, `Superalgebra.polyDeRhamG₀_def`,
  `Superalgebra.instIsConformalHomotopyPairPolyDeRham`, `Superalgebra.dChWeight_polyDeRham_zero`,
  `Superalgebra.polyDeRhamWeightZeroEquiv`: polynomial de Rham conformal homotopy complex over an
  arbitrary commutative ring `R`.
- `Superalgebra.polyDeRhamWeightZeroCohomologyEquiv`, `Superalgebra.polyDeRhamCohomologyEquiv`,
  `Superalgebra.instNontrivialPolyDeRhamWeightZeroCohomology`,
  `Superalgebra.instNontrivialPolyDeRhamCohomology`, `Superalgebra.polyDeRham_exact_succ`,
  `Superalgebra.not_isConformalHomotopyPair_zero_polyDeRhamGrading`: rational cohomology
  identifications and negative witness.
-/

@[expose] public section

namespace Superalgebra

/-! ### Explicit positive and negative polynomial de Rham witnesses -/

section PolyDeRhamWitnesses
variable (R : Type*) [CommRing R]

/-- Conformal-weight grading `𝒲_0 = R · (e_0, 0)`, `𝒲_{n+1} = R · (e_{n+1}, 0) ⊕ R · (0, e_n)`
modeling the polynomial de Rham complex `R[t] ⊕ R[t] dt` on `(ℕ →₀ R) × (ℕ →₀ R)`. -/
noncomputable def polyDeRhamGrading : ℕ → Submodule R ((ℕ →₀ R) × (ℕ →₀ R))
  | 0 => LinearMap.range ((LinearMap.inl R (ℕ →₀ R) (ℕ →₀ R)).comp (Finsupp.lsingle 0))
  | n + 1 => LinearMap.range (LinearMap.prodMap (Finsupp.lsingle (n + 1)) (Finsupp.lsingle n))

/-- Weight-`0` submodule of `Superalgebra.polyDeRhamGrading R`. -/
theorem polyDeRhamGrading_zero :
    polyDeRhamGrading R 0 =
      LinearMap.range ((LinearMap.inl R (ℕ →₀ R) (ℕ →₀ R)).comp (Finsupp.lsingle 0)) := rfl

/-- Weight-`(n + 1)` submodule of `Superalgebra.polyDeRhamGrading R`. -/
theorem polyDeRhamGrading_succ (n : ℕ) :
    polyDeRhamGrading R (n + 1) =
      LinearMap.range (LinearMap.prodMap (Finsupp.lsingle (n + 1)) (Finsupp.lsingle n)) := rfl

/-- Every 0-form basis element `(single k r, 0)` lies in `polyDeRhamGrading R k`. -/
theorem single_inl_mem_polyDeRhamGrading (k : ℕ) (r : R) :
    (Finsupp.single k r, (0 : ℕ →₀ R)) ∈ polyDeRhamGrading R k := by
  cases k with
  | zero => exact ⟨r, by simp⟩
  | succ n => exact ⟨(r, 0), by simp [LinearMap.prodMap_apply]⟩

/-- Every 1-form basis element `(0, single n s)` lies in `polyDeRhamGrading R (n + 1)`. -/
theorem single_inr_mem_polyDeRhamGrading (n : ℕ) (s : R) :
    ((0 : ℕ →₀ R), Finsupp.single n s) ∈ polyDeRhamGrading R (n + 1) :=
  ⟨(0, s), by simp [LinearMap.prodMap_apply]⟩

/-- Linear-map form of `single_inl_mem_polyDeRhamGrading` for `LinearMap.codRestrict`. -/
theorem lsingle_inl_mem_polyDeRhamGrading (k : ℕ) (r : R) :
    ((LinearMap.inl R (ℕ →₀ R) (ℕ →₀ R)).comp (Finsupp.lsingle k)) r ∈
      polyDeRhamGrading R k := by simpa using single_inl_mem_polyDeRhamGrading R k r

/-- Linear-map form of `single_inr_mem_polyDeRhamGrading` for `LinearMap.codRestrict`. -/
theorem lsingle_inr_mem_polyDeRhamGrading (n : ℕ) (s : R) :
    ((LinearMap.inr R (ℕ →₀ R) (ℕ →₀ R)).comp (Finsupp.lsingle n)) s ∈
      polyDeRhamGrading R (n + 1) := by simpa using single_inr_mem_polyDeRhamGrading R n s

/-- Internal direct-sum decomposition of `(ℕ →₀ R) × (ℕ →₀ R)` by `polyDeRhamGrading R`. -/
noncomputable instance instDecompositionPolyDeRhamGrading :
    DirectSum.Decomposition (polyDeRhamGrading R) :=
  DirectSum.Decomposition.ofLinearMap (polyDeRhamGrading R)
    ((Finsupp.lsum R fun k : ℕ ↦
        (DirectSum.lof R ℕ (fun i ↦ polyDeRhamGrading R i) k).comp
          (((LinearMap.inl R (ℕ →₀ R) (ℕ →₀ R)).comp (Finsupp.lsingle k)).codRestrict
            (polyDeRhamGrading R k) (lsingle_inl_mem_polyDeRhamGrading R k))).coprod
      (Finsupp.lsum R fun n : ℕ ↦
        (DirectSum.lof R ℕ (fun i ↦ polyDeRhamGrading R i) (n + 1)).comp
          (((LinearMap.inr R (ℕ →₀ R) (ℕ →₀ R)).comp (Finsupp.lsingle n)).codRestrict
            (polyDeRhamGrading R (n + 1)) (lsingle_inr_mem_polyDeRhamGrading R n))))
    (LinearMap.prod_ext
      (Finsupp.lhom_ext' fun _ ↦ LinearMap.ext fun _ ↦ by simp)
      (Finsupp.lhom_ext' fun _ ↦ LinearMap.ext fun _ ↦ by simp))
    (DirectSum.linearMap_ext R fun k ↦ LinearMap.ext fun y ↦ by
      cases k with
      | zero =>
        obtain ⟨r, hr⟩ := y.2
        have hy : y = ⟨(Finsupp.single 0 r, 0), single_inl_mem_polyDeRhamGrading R 0 r⟩ :=
          Subtype.ext (by simpa using hr.symm)
        subst hy
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.coprod_apply,
          Finsupp.lsum_single, map_zero, add_zero, LinearMap.id_apply]
        congr 1
      | succ n =>
        obtain ⟨⟨r, s⟩, hrs⟩ := y.2
        have hsplit :
            y = ⟨(Finsupp.single (n + 1) r, 0), single_inl_mem_polyDeRhamGrading R (n + 1) r⟩ +
                ⟨(0, Finsupp.single n s), single_inr_mem_polyDeRhamGrading R n s⟩ :=
          Subtype.ext (by simpa [LinearMap.prodMap_apply] using hrs.symm)
        rw [hsplit, map_add, map_add]
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.coprod_apply,
          Finsupp.lsum_single, map_zero, add_zero, zero_add, LinearMap.id_apply]
        congr 1)

/-- Polynomial de Rham differential `(f, g) ↦ (0, ∑_{n≥0} (n + 1) f(n + 1) e_n)`. -/
noncomputable def polyDeRhamD : (ℕ →₀ R) × (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) × (ℕ →₀ R) :=
  (LinearMap.inr R (ℕ →₀ R) (ℕ →₀ R)).comp
    ((Finsupp.lsum R fun
        | 0 => 0
        | n + 1 => ((n + 1 : ℕ) : R) • (Finsupp.lsingle n : R →ₗ[R] ℕ →₀ R)).comp
      (LinearMap.fst R (ℕ →₀ R) (ℕ →₀ R)))

/-- Definitional unfolding of `Superalgebra.polyDeRhamD`. -/
theorem polyDeRhamD_def :
    polyDeRhamD R =
      (LinearMap.inr R (ℕ →₀ R) (ℕ →₀ R)).comp
        ((Finsupp.lsum R fun
            | 0 => 0
            | n + 1 => ((n + 1 : ℕ) : R) • (Finsupp.lsingle n : R →ₗ[R] ℕ →₀ R)).comp
          (LinearMap.fst R (ℕ →₀ R) (ℕ →₀ R))) := rfl

/-- `polyDeRhamD R` annihilates constant `0`-forms `(Finsupp.single 0 r, g)`. -/
@[simp, grind =] theorem polyDeRhamD_single_zero_left (r : R) (g : ℕ →₀ R) :
    polyDeRhamD R (Finsupp.single 0 r, g) = (0, 0) := by simp [polyDeRhamD]

/-- Action of `polyDeRhamD R` on a degree-`(n + 1)` monomial `0`-form. -/
@[simp, grind =] theorem polyDeRhamD_single_succ_left (n : ℕ) (r : R) (g : ℕ →₀ R) :
    polyDeRhamD R (Finsupp.single (n + 1) r, g) =
      (0, Finsupp.single n (((n + 1 : ℕ) : R) * r)) := by simp [polyDeRhamD, smul_eq_mul]

/-- `polyDeRhamD R` vanishes on pure `1`-forms `(0, g)`. -/
@[simp, grind =] theorem polyDeRhamD_zero_left (g : ℕ →₀ R) :
    polyDeRhamD R (0, g) = (0, 0) := by simp [polyDeRhamD]

/-- Euler interior contraction `(f, g) ↦ (∑_{n≥0} g(n) e_{n+1}, 0)` on `(ℕ →₀ R) × (ℕ →₀ R)`. -/
noncomputable def polyDeRhamG₀ : (ℕ →₀ R) × (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) × (ℕ →₀ R) :=
  (LinearMap.inl R (ℕ →₀ R) (ℕ →₀ R)).comp
    ((Finsupp.lsum R fun n : ℕ ↦ (Finsupp.lsingle (n + 1) : R →ₗ[R] ℕ →₀ R)).comp
      (LinearMap.snd R (ℕ →₀ R) (ℕ →₀ R)))

/-- Definitional unfolding of `Superalgebra.polyDeRhamG₀`. -/
theorem polyDeRhamG₀_def :
    polyDeRhamG₀ R =
      (LinearMap.inl R (ℕ →₀ R) (ℕ →₀ R)).comp
        ((Finsupp.lsum R fun n : ℕ ↦ (Finsupp.lsingle (n + 1) : R →ₗ[R] ℕ →₀ R)).comp
          (LinearMap.snd R (ℕ →₀ R) (ℕ →₀ R))) := rfl

/-- `polyDeRhamG₀ R` vanishes on pure `0`-forms `(f, 0)`. -/
@[simp, grind =] theorem polyDeRhamG₀_zero_right (f : ℕ →₀ R) :
    polyDeRhamG₀ R (f, 0) = (0, 0) := by simp [polyDeRhamG₀]

/-- Action of `polyDeRhamG₀ R` on a degree-`n` monomial `1`-form. -/
@[simp, grind =] theorem polyDeRhamG₀_single_right (f : ℕ →₀ R) (n : ℕ) (s : R) :
    polyDeRhamG₀ R (f, Finsupp.single n s) = (Finsupp.single (n + 1) s, 0) := by simp [polyDeRhamG₀]

/-- Positive witness: `(polyDeRhamD R, polyDeRhamG₀ R)` satisfies `IsConformalHomotopyPair` with
respect to `polyDeRhamGrading R` over any commutative ring `R`. -/
instance instIsConformalHomotopyPairPolyDeRham :
    IsConformalHomotopyPair (polyDeRhamGrading R) (polyDeRhamD R) (polyDeRhamG₀ R) where
  dCh_mem n {_} hv := by
    cases n with
    | zero =>
      obtain ⟨r, rfl⟩ := hv
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.inl_apply,
        polyDeRhamD_single_zero_left]
      exact (polyDeRhamGrading R 0).zero_mem
    | succ m =>
      obtain ⟨⟨r, s⟩, rfl⟩ := hv
      simpa [LinearMap.prodMap_apply] using
        single_inr_mem_polyDeRhamGrading R m (((m + 1 : ℕ) : R) * r)
  G₀_mem n {_} hv := by
    cases n with
    | zero =>
      obtain ⟨r, rfl⟩ := hv
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.inl_apply,
        polyDeRhamG₀_zero_right]
      exact (polyDeRhamGrading R 0).zero_mem
    | succ m =>
      obtain ⟨⟨r, s⟩, rfl⟩ := hv
      simpa [LinearMap.prodMap_apply] using single_inl_mem_polyDeRhamGrading R (m + 1) s
  dCh_sq := LinearMap.ext fun ⟨_, _⟩ ↦ by simp [polyDeRhamD]
  anticomm_on_weight n {_} hv := by
    cases n with
    | zero => obtain ⟨r, rfl⟩ := hv; simp
    | succ m => obtain ⟨⟨r, s⟩, rfl⟩ := hv; simp [LinearMap.prodMap_apply, smul_eq_mul]

/-- On weight `0`, the restricted polynomial de Rham differential vanishes identically. -/
theorem dChWeight_polyDeRham_zero :
    dChWeight (polyDeRhamGrading R) (polyDeRhamD R) 0 = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    obtain ⟨r, hr⟩ := x.2
    rw [coe_dChWeight_of_isConformalHomotopyPair (polyDeRhamGrading R)
      (polyDeRhamD R) (polyDeRhamG₀ R) 0 x, ← hr]
    simp

/-- Canonical `R`-linear isomorphism `polyDeRhamGrading R 0 ≃ₗ[R] R` extracting the constant
`0`-form coefficient at degree `0`. -/
noncomputable def polyDeRhamWeightZeroEquiv : polyDeRhamGrading R 0 ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap
    (((Finsupp.lapply 0).comp (LinearMap.fst R (ℕ →₀ R) (ℕ →₀ R))).comp
      (polyDeRhamGrading R 0).subtype)
    (((LinearMap.inl R (ℕ →₀ R) (ℕ →₀ R)).comp (Finsupp.lsingle 0)).codRestrict
      (polyDeRhamGrading R 0) (lsingle_inl_mem_polyDeRhamGrading R 0))
    (LinearMap.ext fun _ ↦ by simp)
    (LinearMap.ext fun x ↦ by
      obtain ⟨r, hr⟩ := x.2
      have h0 : x.1.1 0 = r := by
        simpa using congrArg (fun p : (ℕ →₀ R) × (ℕ →₀ R) ↦ p.1 0) hr.symm
      exact Subtype.ext (by simpa [h0] using hr))

/-- Definitional unfolding of `Superalgebra.polyDeRhamWeightZeroEquiv`. -/
theorem polyDeRhamWeightZeroEquiv_def :
    polyDeRhamWeightZeroEquiv R =
      LinearEquiv.ofLinearMap
        (((Finsupp.lapply 0).comp (LinearMap.fst R (ℕ →₀ R) (ℕ →₀ R))).comp
          (polyDeRhamGrading R 0).subtype)
        (((LinearMap.inl R (ℕ →₀ R) (ℕ →₀ R)).comp (Finsupp.lsingle 0)).codRestrict
          (polyDeRhamGrading R 0) (lsingle_inl_mem_polyDeRhamGrading R 0))
        (LinearMap.ext fun _ ↦ by simp)
        (LinearMap.ext fun x ↦ by
          obtain ⟨r, hr⟩ := x.2
          have h0 : x.1.1 0 = r := by
            simpa using congrArg (fun p : (ℕ →₀ R) × (ℕ →₀ R) ↦ p.1 0) hr.symm
          exact Subtype.ext (by simpa [h0] using hr)) := rfl

/-- Forward evaluation formula for `Superalgebra.polyDeRhamWeightZeroEquiv`. -/
@[simp, grind =] theorem polyDeRhamWeightZeroEquiv_apply (x : polyDeRhamGrading R 0) :
    polyDeRhamWeightZeroEquiv R x = x.1.1 0 := rfl

/-- Inverse evaluation formula for `Superalgebra.polyDeRhamWeightZeroEquiv`. -/
@[simp, grind =] theorem polyDeRhamWeightZeroEquiv_symm_apply (r : R) :
    (polyDeRhamWeightZeroEquiv R).symm r =
      ⟨(Finsupp.single 0 r, 0), single_inl_mem_polyDeRhamGrading R 0 r⟩ := rfl

end PolyDeRhamWitnesses

section RatPolyDeRhamWitnesses

/-- Explicit `ℚ`-linear isomorphism identifying the weight-`0` cohomology of the polynomial de Rham
witness on `(ℕ →₀ ℚ) × (ℕ →₀ ℚ)` with `ℚ`. -/
noncomputable def polyDeRhamWeightZeroCohomologyEquiv :
    LinearMap.endCohomology (dChWeight (polyDeRhamGrading ℚ) (polyDeRhamD ℚ) 0) ≃ₗ[ℚ] ℚ :=
  (LinearMap.endCohomologyEquivOfEqZero (dChWeight_polyDeRham_zero ℚ)).trans
    (polyDeRhamWeightZeroEquiv ℚ)

/-- Definitional unfolding of `Superalgebra.polyDeRhamWeightZeroCohomologyEquiv`. -/
theorem polyDeRhamWeightZeroCohomologyEquiv_def :
    polyDeRhamWeightZeroCohomologyEquiv =
      (LinearMap.endCohomologyEquivOfEqZero (dChWeight_polyDeRham_zero ℚ)).trans
        (polyDeRhamWeightZeroEquiv ℚ) := rfl

/-- Forward action of `Superalgebra.polyDeRhamWeightZeroCohomologyEquiv` on a cocycle class. -/
@[simp, grind =] theorem polyDeRhamWeightZeroCohomologyEquiv_mk
    (z : LinearMap.ker (dChWeight (polyDeRhamGrading ℚ) (polyDeRhamD ℚ) 0)) :
    polyDeRhamWeightZeroCohomologyEquiv (Submodule.Quotient.mk z) = z.1.1.1 0 := rfl

/-- Inverse action of `Superalgebra.polyDeRhamWeightZeroCohomologyEquiv` on `q : ℚ`. -/
@[simp, grind =] theorem polyDeRhamWeightZeroCohomologyEquiv_symm_apply (q : ℚ) :
    polyDeRhamWeightZeroCohomologyEquiv.symm q =
      Submodule.Quotient.mk
        ⟨⟨(Finsupp.single 0 q, 0), single_inl_mem_polyDeRhamGrading ℚ 0 q⟩,
          LinearMap.congr_fun (dChWeight_polyDeRham_zero ℚ) _⟩ := rfl

/-- Explicit `ℚ`-linear isomorphism identifying the global cohomology of `polyDeRhamD ℚ` on
`(ℕ →₀ ℚ) × (ℕ →₀ ℚ)` with `ℚ` via `msvCohomologyLinearEquiv`. -/
noncomputable def polyDeRhamCohomologyEquiv :
    LinearMap.endCohomology (polyDeRhamD ℚ) ≃ₗ[ℚ] ℚ :=
  (msvCohomologyLinearEquiv (polyDeRhamGrading ℚ) (polyDeRhamD ℚ) (polyDeRhamG₀ ℚ)).symm.trans
    polyDeRhamWeightZeroCohomologyEquiv

/-- Definitional unfolding of `Superalgebra.polyDeRhamCohomologyEquiv`. -/
theorem polyDeRhamCohomologyEquiv_def :
    polyDeRhamCohomologyEquiv =
      (msvCohomologyLinearEquiv (polyDeRhamGrading ℚ) (polyDeRhamD ℚ) (polyDeRhamG₀ ℚ)).symm.trans
        polyDeRhamWeightZeroCohomologyEquiv := rfl

/-- Forward action of `Superalgebra.polyDeRhamCohomologyEquiv` on a cocycle class. -/
@[simp, grind =] theorem polyDeRhamCohomologyEquiv_mk (w : LinearMap.ker (polyDeRhamD ℚ)) :
    polyDeRhamCohomologyEquiv (Submodule.Quotient.mk w) =
      (weightZeroProj (polyDeRhamGrading ℚ) (w : (ℕ →₀ ℚ) × (ℕ →₀ ℚ))).1.1 0 := rfl

/-- Inverse action of `Superalgebra.polyDeRhamCohomologyEquiv` on `q : ℚ`. -/
@[simp, grind =] theorem polyDeRhamCohomologyEquiv_symm_apply (q : ℚ) :
    polyDeRhamCohomologyEquiv.symm q =
      Submodule.Quotient.mk
        ⟨(Finsupp.single 0 q, 0), by simp⟩ := rfl

/-- Nontriviality of the weight-`0` cohomology module in the `(ℕ →₀ ℚ) × (ℕ →₀ ℚ)` witness. -/
instance instNontrivialPolyDeRhamWeightZeroCohomology :
    Nontrivial (LinearMap.endCohomology (dChWeight (polyDeRhamGrading ℚ) (polyDeRhamD ℚ) 0)) :=
  polyDeRhamWeightZeroCohomologyEquiv.toEquiv.nontrivial

/-- Nontriviality of the global cohomology module `endCohomology (polyDeRhamD ℚ)`. -/
instance instNontrivialPolyDeRhamCohomology :
    Nontrivial (LinearMap.endCohomology (polyDeRhamD ℚ)) :=
  polyDeRhamCohomologyEquiv.toEquiv.nontrivial

/-- Acyclicity of all positive conformal weights `n + 1 ≥ 1` in the `(ℕ →₀ ℚ) × (ℕ →₀ ℚ)`
polynomial de Rham witness. -/
theorem polyDeRham_exact_succ (n : ℕ) :
    LinearMap.ker (dChWeight (polyDeRhamGrading ℚ) (polyDeRhamD ℚ) (n + 1)) =
      LinearMap.range (dChWeight (polyDeRhamGrading ℚ) (polyDeRhamD ℚ) (n + 1)) :=
  exact_on_succ_weight (polyDeRhamGrading ℚ) (polyDeRhamD ℚ) (polyDeRhamG₀ ℚ) n

/-- Negative witness on `(ℕ →₀ ℚ) × (ℕ →₀ ℚ)`: the zero endomorphisms `(0, 0)` preserve
`polyDeRhamGrading ℚ` and square to zero, yet fail `IsConformalHomotopyPair` because weight `1` is
nontrivial. -/
theorem not_isConformalHomotopyPair_zero_polyDeRhamGrading :
    ¬ IsConformalHomotopyPair (polyDeRhamGrading ℚ) 0 0 := fun h ↦ by
  have hv : (Finsupp.single 1 (1 : ℚ), (0 : ℕ →₀ ℚ)) ∈ polyDeRhamGrading ℚ 1 :=
    single_inl_mem_polyDeRhamGrading ℚ 1 1
  have h1 := @IsConformalHomotopyPair.anticomm_on_weight _ _ _ _ _ (polyDeRhamGrading ℚ) _ 0 0 h 1
    _ hv
  have heval := congrArg (fun p : (ℕ →₀ ℚ) × (ℕ →₀ ℚ) ↦ p.1 1) h1
  simp at heval

end RatPolyDeRhamWitnesses

end Superalgebra
