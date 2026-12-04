module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.KatzMiddleConvolution.JordanBlocks
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Primary Decomposition, Centralizer Dimension Formula, and Range-Shift Invariants

Building on `JordanBlocks`, this module proves the full algebraically closed linear algebra
toolkit for the Dettweiler–Reiter proof of Katz's middle-convolution rank-reduction and physical
rigidity theorem:

* Primary decomposition into maximal generalized eigenspaces (`primaryDecompositionEquiv`);
* Exact centralizer dimension formula
  $\dim_E Z(f) = \sum_{\lambda \in S} \sum_{m < \dim_E V} b_m(f - \lambda I)^2$
  (`finrank_endCentralizer_eq_sum`) and the upper bound
  $\dim_E Z(f) \le (\dim_E V) \cdot \max_\lambda \dim_E \ker(f - \lambda I)$
  (`finrank_endCentralizer_le_finrank_mul`);
* Conjugacy criterion via kernel power dimensions (`endConjugate_of_kerPowDim_eq`);
* The range-restriction Jordan shift theorem (`range_shift_jordan_invariants`): if
  $\mathrm{range}(F - c_1 I) \simeq \mathrm{range}(g - c_2 I)$ intertwines $F$ and $g$ with
  $c_1 \neq c_2$, then all Jordan block counts of $F$ are determined by those of $g$, and
  $\dim_E Z(F) - \dim_E Z(g) = (r' - r + d)^2 - d^2$ where $d = \dim_E \ker(g - c_2 I)$.

## References

* M. Dettweiler and S. Reiter (2000), *An algorithm of Katz and its application to the inverse
  Galois problem*, J. Symbolic Comput. 30 (6), 761–798, DOI `10.1006/jsco.2000.0382`.
* H. Völklein (2001), *The braid group and linear rigidity*, Geom. Dedicata 84, 135–150,
  DOI `10.1023/A:1010394025558`.
-/

public noncomputable section

open Finset

namespace PaperLib.AlgebraicGeometry.PerverseSheaves

/-! ### 1. Primary Decomposition over an Algebraically Closed Field -/

/-- `f - μ • 1` preserves the maximal generalized eigenspace `f.maxGenEigenspace μ`. -/
theorem mapsTo_maxGenEigenspace_sub_smul {E V : Type*} [Field E]
    [AddCommGroup V] [Module E V] (f : Module.End E V) (μ : E) :
    ∀ x ∈ f.maxGenEigenspace μ, (f - μ • 1) x ∈ f.maxGenEigenspace μ := by
  intro x hx
  rw [Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hk, map_zero]

/-- The restriction of `f - λ • 1` to the maximal generalized eigenspace
`f.maxGenEigenspace λ` is nilpotent in finite dimensions. -/
theorem isNilpotent_restrict_maxGenEigenspace {E V : Type*} [Field E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (f : Module.End E V) (μ : E) :
    IsNilpotent ((f - μ • 1).restrict (mapsTo_maxGenEigenspace_sub_smul f μ)) := by
  let W := f.maxGenEigenspace μ
  let N : Module.End E W := (f - μ • 1).restrict (mapsTo_maxGenEigenspace_sub_smul f μ)
  have hpow : ∀ (k : ℕ) (x : W), ((N ^ k) x).1 = ((f - μ • 1) ^ k) x.1 := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
      rfl
  let b := Module.finBasis E W
  have hex : ∀ i : Fin (Module.finrank E W), ∃ k : ℕ, ((f - μ • 1) ^ k) (b i).1 = 0 :=
    fun i ↦ (Module.End.mem_maxGenEigenspace f μ (b i).1).mp (b i).2
  choose k hk using hex
  let d := Finset.univ.sup k
  refine ⟨d, ?_⟩
  apply b.ext
  intro i
  apply Subtype.ext
  rw [hpow, LinearMap.zero_apply, Submodule.coe_zero]
  change ((f - μ • 1) ^ univ.sup k) (b i).1 = 0
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) (mem_univ i))
  rw [hr, add_comm, pow_add, mul_apply_eq_comp, hk i, map_zero]

private lemma mapsTo_maxGenEigenspace_of_comm {E V : Type*} [Field E]
    [AddCommGroup V] [Module E V] {f X : Module.End E V} (hX : X * f = f * X) (μ : E) :
    ∀ x ∈ f.maxGenEigenspace μ, X x ∈ f.maxGenEigenspace μ := by
  intro x hx
  rw [Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  have hsub : X * (f - μ • 1) = (f - μ • 1) * X := by
    rw [mul_sub, sub_mul, hX, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hpow : ∀ r : ℕ, X * (f - μ • 1) ^ r = (f - μ • 1) ^ r * X := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      calc X * (f - μ • 1) ^ (r + 1) = (X * (f - μ • 1) ^ r) * (f - μ • 1) := by
            rw [pow_succ, mul_assoc]
        _ = ((f - μ • 1) ^ r * X) * (f - μ • 1) := by rw [ih]
        _ = (f - μ • 1) ^ r * (X * (f - μ • 1)) := by rw [mul_assoc]
        _ = (f - μ • 1) ^ r * ((f - μ • 1) * X) := by rw [hsub]
        _ = (f - μ • 1) ^ (r + 1) * X := by rw [pow_succ, mul_assoc]
  have h1 := congrArg (fun g ↦ g x) (hpow k)
  simpa [mul_apply_eq_comp, hk] using h1.symm

/-- For any finite set `S : Finset E` containing all eigenvalues of `f` (meaning
`∀ μ ∉ S, f.maxGenEigenspace μ = ⊥`), `V` decomposes as the direct product of `f.maxGenEigenspace μ`
over `μ ∈ S`. -/
def primaryDecompositionEquiv {E V : Type*} [Field E] [IsAlgClosed E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (f : Module.End E V) (S : Finset E)
    (hS : ∀ μ : E, μ ∉ S → f.maxGenEigenspace μ = ⊥) :
    (∀ μ : S, f.maxGenEigenspace μ.1) ≃ₗ[E] V := by
  let g : (∀ μ : S, f.maxGenEigenspace μ.1) →ₗ[E] V :=
    { toFun := fun v ↦ ∑ μ : S, (v μ).1
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c _ ↦ by simp [Finset.smul_sum] }
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · classical
    rw [LinearMap.ker_eq_bot.symm, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hind : iSupIndep (fun μ : S ↦ f.maxGenEigenspace μ.1) :=
      (Module.End.independent_maxGenEigenspace f).comp Subtype.val_injective
    ext μ
    have hdisj : Disjoint (f.maxGenEigenspace μ.1)
        (⨆ ν ∈ (univ.erase μ), f.maxGenEigenspace ν.1) :=
      hind.disjoint_biSup (notMem_erase μ univ)
    have hneg : (v μ).1 = -(∑ ν ∈ univ.erase μ, (v ν).1) :=
      eq_neg_of_add_eq_zero_left
        ((Finset.add_sum_erase univ (fun ν ↦ (v ν).1) (mem_univ μ)).trans hv)
    have hmem_rhs : (v μ).1 ∈ ⨆ ν ∈ univ.erase μ, f.maxGenEigenspace ν.1 := by
      rw [hneg]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun ν hν ↦
        Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν (v ν).2))
    exact Submodule.disjoint_def.mp hdisj _ (v μ).2 hmem_rhs
  · intro x
    have htop : ⨆ μ : S, f.maxGenEigenspace μ.1 = ⊤ := by
      rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
      apply le_antisymm
      · exact iSup_le fun μ ↦ le_iSup f.maxGenEigenspace μ.1
      · refine iSup_le fun μ ↦ ?_
        by_cases hμ : μ ∈ S
        · exact le_iSup (fun ν : S ↦ f.maxGenEigenspace ν.1) ⟨μ, hμ⟩
        · rw [hS μ hμ]; exact bot_le
    have hmem : x ∈ ⨆ μ : S, f.maxGenEigenspace μ.1 := htop.symm ▸ Submodule.mem_top
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hmem
    obtain ⟨c, hc_mem, hc_sum⟩ := hmem
    refine ⟨fun μ ↦ ⟨c μ, hc_mem μ⟩, ?_⟩
    simpa [g, Finsupp.sum_fintype] using hc_sum

@[simp]
theorem primaryDecompositionEquiv_apply {E V : Type*} [Field E] [IsAlgClosed E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (f : Module.End E V) (S : Finset E)
    (hS : ∀ μ : E, μ ∉ S → f.maxGenEigenspace μ = ⊥)
    (w : ∀ μ : S, f.maxGenEigenspace μ.1) :
    primaryDecompositionEquiv f S hS w = ∑ μ : S, (w μ).1 := by
  simp [primaryDecompositionEquiv]

/-- Finite set of all eigenvalues of `f` (all roots of `minpoly E f`). -/
def eigenvalueFinset {E V : Type*} [Field E] [DecidableEq E] [AddCommGroup V] [Module E V]
    (f : Module.End E V) : Finset E :=
  (minpoly E f).roots.toFinset

theorem maxGenEigenspace_eq_bot_of_notMem_eigenvalueFinset {E V : Type*} [Field E] [DecidableEq E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (f : Module.End E V) {μ : E} (hμ : μ ∉ eigenvalueFinset f) :
    f.maxGenEigenspace μ = ⊥ := by
  by_contra hne
  have hgen : f.HasGenEigenvalue μ (Module.finrank E V) := by
    change f.genEigenspace μ (Module.finrank E V) ≠ ⊥
    rwa [← Module.End.maxGenEigenspace_eq_genEigenspace_finrank]
  have heig : f.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasGenEigenvalue hgen
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv.right
  have hv_apply : f v = μ • v := hv.apply_eq_smul
  have haeval : ∀ p : Polynomial E, (Polynomial.aeval f p) v = (p.eval μ) • v := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq, add_smul]
    | monomial n a =>
      have hpow : ∀ k : ℕ, (f ^ k) v = μ ^ k • v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv_apply, smul_smul, pow_succ]
      simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow, smul_smul]
  have heval0 : (minpoly E f).eval μ = 0 := by
    have h0 := haeval (minpoly E f)
    rw [minpoly.aeval, LinearMap.zero_apply] at h0
    exact (smul_eq_zero.mp h0.symm).resolve_right hv_ne
  have hne0 : minpoly E f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral f)
  have hmem : μ ∈ eigenvalueFinset f := by
    simp [eigenvalueFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot, heval0]
  exact hμ hmem

theorem kerPowDim_eq_kerPowDim_restrict_maxGenEigenspace {E V : Type*} [Field E]
    [AddCommGroup V] [Module E V] (f : Module.End E V) (μ : E) (m : ℕ) :
    kerPowDim (f - μ • 1) m =
      kerPowDim ((f - μ • 1).restrict (mapsTo_maxGenEigenspace_sub_smul f μ)) m := by
  let W := f.maxGenEigenspace μ
  let N : Module.End E W := (f - μ • 1).restrict (mapsTo_maxGenEigenspace_sub_smul f μ)
  have hpow : ∀ (k : ℕ) (x : W), ((N ^ k) x).1 = ((f - μ • 1) ^ k) x.1 := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
      rfl
  let e : LinearMap.ker ((f - μ • 1) ^ m) ≃ₗ[E] LinearMap.ker (N ^ m) :=
    { toFun := fun x ↦ ⟨⟨x.1, (Module.End.mem_maxGenEigenspace f μ x.1).mpr
          ⟨m, LinearMap.mem_ker.mp x.2⟩⟩, by
        rw [LinearMap.mem_ker]; apply Subtype.ext; rw [hpow]; exact LinearMap.mem_ker.mp x.2⟩
      invFun := fun y ↦ ⟨y.1.1, by
        rw [LinearMap.mem_ker, ← hpow, LinearMap.mem_ker.mp y.2]; rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e.finrank_eq

theorem jordanBlockCount_eq_zero_of_ge_finrank {E V : Type*} [Field E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (f : Module.End E V) (μ : E) {m : ℕ} (hm : Module.finrank E V ≤ m) :
    jordanBlockCount (f - μ • 1) m = 0 := by
  rw [jordanBlockCount_eq_sub, kerPowDim_eq_kerPowDim_restrict_maxGenEigenspace,
    kerPowDim_eq_kerPowDim_restrict_maxGenEigenspace, ← jordanBlockCount_eq_sub]
  exact jordanBlockCount_eq_zero_of_isNilpotent (isNilpotent_restrict_maxGenEigenspace f μ)
    ((Submodule.finrank_le _).trans hm)

/-- **Exact Centralizer Dimension Formula over an Algebraically Closed Field**:
for any finite set `S` containing all eigenvalues of `f : Module.End E V`,
$$\dim_E Z(f) = \sum_{\mu \in S} \sum_{m = 0}^{\dim V - 1} b_m(f - \mu I)^2.$$ -/
theorem finrank_endCentralizer_eq_sum {E V : Type*} [Field E] [IsAlgClosed E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (f : Module.End E V) (S : Finset E)
    (hS : ∀ μ : E, μ ∉ S → f.maxGenEigenspace μ = ⊥) :
    Module.finrank E (endCentralizer f) =
      ∑ μ ∈ S, ∑ m ∈ Finset.range (Module.finrank E V), (jordanBlockCount (f - μ • 1) m) ^ 2 := by
  classical
  let eV := primaryDecompositionEquiv f S hS
  let N : ∀ μ : S, Module.End E (f.maxGenEigenspace μ.1) :=
    fun μ ↦ (f - μ.1 • 1).restrict (mapsTo_maxGenEigenspace_sub_smul f μ.1)
  have hf_maps : ∀ μ : S, ∀ x ∈ f.maxGenEigenspace μ.1, f x ∈ f.maxGenEigenspace μ.1 :=
    fun μ ↦ mapsTo_maxGenEigenspace_of_comm rfl μ.1
  let fR : ∀ μ : S, Module.End E (f.maxGenEigenspace μ.1) :=
    fun μ ↦ f.restrict (hf_maps μ)
  have hN_eq : ∀ μ : S, N μ = fR μ - μ.1 • 1 := fun μ ↦ by
    ext x; simp [N, fR, Module.End.one_eq_id]
  let Φ : endCentralizer f ≃ₗ[E] ∀ μ : S, endCentralizer (fR μ) :=
    { toFun := fun X μ ↦ ⟨X.1.restrict (mapsTo_maxGenEigenspace_of_comm X.2 μ.1), by
        rw [mem_endCentralizer_iff]
        ext x
        have hx := congrArg (fun g ↦ g x.1) X.2
        simpa [fR, mul_apply_eq_comp] using hx⟩
      invFun := fun Y ↦
        ⟨eV.toLinearMap.comp
            ((LinearMap.pi fun μ : S ↦ (Y μ).1.comp (LinearMap.proj μ)).comp eV.symm.toLinearMap),
          by
            rw [mem_endCentralizer_iff]
            ext v
            have hf_eV : ∀ w : ∀ μ : S, f.maxGenEigenspace μ.1,
                f (eV w) = eV (fun μ ↦ fR μ (w μ)) := fun w ↦ by
              simp only [eV, primaryDecompositionEquiv_apply, map_sum]; rfl
            let w := eV.symm v
            have hw : v = eV w := (eV.apply_symm_apply v).symm
            rw [hw]
            simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_coe,
              eV.symm_apply_apply]
            rw [hf_eV, eV.symm_apply_apply, hf_eV]
            congr 1; ext μ
            simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
            have hY := congrArg (fun g ↦ g (w μ)) (Y μ).2
            simpa [mul_apply_eq_comp] using hY⟩
      map_add' := fun _ _ ↦ by ext μ x; rfl
      map_smul' := fun _ _ ↦ by ext μ x; rfl
      left_inv := fun X ↦ by
        apply Subtype.ext
        ext v
        have hw : v = eV (eV.symm v) := (eV.apply_symm_apply v).symm
        conv_rhs => rw [hw]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [primaryDecompositionEquiv_apply, primaryDecompositionEquiv_apply, map_sum]
        rfl
      right_inv := fun Y ↦ by
        ext μ x
        let w : ∀ ν : S, f.maxGenEigenspace ν.1 := fun ν ↦ if h : ν = μ then h ▸ x else 0
        have heVw : eV w = x.1 := by
          rw [primaryDecompositionEquiv_apply]
          rw [Finset.sum_eq_single μ]
          · simp [w]
          · intro ν _ hne; simp [w, hne]
          · intro h; exact absurd (mem_univ _) h
        change (eV (fun ν ↦ (Y ν).1 (eV.symm x.1 ν))) = ((Y μ).1 x).1
        rw [← heVw, eV.symm_apply_apply, primaryDecompositionEquiv_apply]
        rw [Finset.sum_eq_single μ]
        · simp [w]
        · intro ν _ hne; simp [w, hne]
        · intro h; exact absurd (mem_univ _) h }
  rw [Φ.finrank_eq, Module.finrank_pi_fintype, ← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← endCentralizer_sub_smul_one (fR μ) μ.1, ← hN_eq μ]
  rw [finrank_endCentralizer_eq_sum_of_isNilpotent (isNilpotent_restrict_maxGenEigenspace f μ.1)]
  have hle : Module.finrank E (f.maxGenEigenspace μ.1) ≤ Module.finrank E V :=
    Submodule.finrank_le _
  have hcong :
      ∑ m ∈ Finset.range (Module.finrank E (f.maxGenEigenspace μ.1)),
        (jordanBlockCount (N μ) m) ^ 2 =
      ∑ m ∈ Finset.range (Module.finrank E (f.maxGenEigenspace μ.1)),
        (jordanBlockCount (f - μ.1 • 1) m) ^ 2 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [jordanBlockCount_eq_sub, kerPowDim_eq_kerPowDim_restrict_maxGenEigenspace]
    rfl
  rw [hcong]
  refine Finset.sum_subset (Finset.range_mono hle) fun m _ hm ↦ ?_
  have hge : Module.finrank E (f.maxGenEigenspace μ.1) ≤ m := by
    simp only [Finset.mem_range] at hm; omega
  have h0 : jordanBlockCount (N μ) m = 0 :=
    jordanBlockCount_eq_zero_of_isNilpotent (isNilpotent_restrict_maxGenEigenspace f μ.1) hge
  have : jordanBlockCount (f - μ.1 • 1) m = jordanBlockCount (N μ) m := by
    simp only [jordanBlockCount_eq_sub, kerPowDim_eq_kerPowDim_restrict_maxGenEigenspace]
    rfl
  rw [this, h0, zero_pow two_ne_zero]

/-- **Centralizer Dimension Upper Bound**: if `d` bounds every eigenspace dimension
`dim ker(f - μ • 1)` for `μ ∈ E`, then `dim Z(f) ≤ dim V * d`. -/
theorem finrank_endCentralizer_le_finrank_mul {E V : Type*} [Field E] [IsAlgClosed E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (f : Module.End E V) {d : ℕ}
    (hd : ∀ μ : E, kerPowDim (f - μ • 1) 1 ≤ d) :
    Module.finrank E (endCentralizer f) ≤ Module.finrank E V * d := by
  classical
  let S := eigenvalueFinset f
  have hS : ∀ μ : E, μ ∉ S → f.maxGenEigenspace μ = ⊥ := fun μ hμ ↦
    maxGenEigenspace_eq_bot_of_notMem_eigenvalueFinset f hμ
  rw [finrank_endCentralizer_eq_sum f S hS]
  have hsum_b :
      ∑ μ ∈ S, ∑ m ∈ Finset.range (Module.finrank E V), jordanBlockCount (f - μ • 1) m =
        Module.finrank E V := by
    have hV : Module.finrank E V = ∑ μ ∈ S, Module.finrank E (f.maxGenEigenspace μ) := by
      rw [← (primaryDecompositionEquiv f S hS).finrank_eq, Module.finrank_pi_fintype,
        Finset.sum_coe_sort S (fun μ ↦ Module.finrank E (f.maxGenEigenspace μ))]
    conv_rhs => rw [hV]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hcong :
        ∑ m ∈ Finset.range (Module.finrank E V), jordanBlockCount (f - μ • 1) m =
        ∑ m ∈ Finset.range (Module.finrank E V),
          jordanBlockCount ((f - μ • 1).restrict (mapsTo_maxGenEigenspace_sub_smul f μ)) m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [jordanBlockCount_eq_sub, kerPowDim_eq_kerPowDim_restrict_maxGenEigenspace,
        kerPowDim_eq_kerPowDim_restrict_maxGenEigenspace, ← jordanBlockCount_eq_sub]
    rw [hcong]
    exact sum_jordanBlockCount_of_isNilpotent (isNilpotent_restrict_maxGenEigenspace f μ)
      (Submodule.finrank_le _)
  calc
    ∑ μ ∈ S, ∑ m ∈ Finset.range (Module.finrank E V), (jordanBlockCount (f - μ • 1) m) ^ 2
      ≤ ∑ μ ∈ S, ∑ m ∈ Finset.range (Module.finrank E V),
          jordanBlockCount (f - μ • 1) m * d := by
        refine Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
        rw [sq]
        refine Nat.mul_le_mul_left _ ?_
        have hb_le : jordanBlockCount (f - μ • 1) m ≤ jordanBlockCount (f - μ • 1) 0 := by
          have hcong_k : ∀ k, jordanBlockCount (f - μ • 1) k =
              jordanBlockCount ((f - μ • 1).restrict (mapsTo_maxGenEigenspace_sub_smul f μ)) k :=
            fun k ↦ by
              simp only [jordanBlockCount_eq_sub, kerPowDim_eq_kerPowDim_restrict_maxGenEigenspace]
          rw [hcong_k m, hcong_k 0]
          exact jordanBlockCount_le_zero_of_isNilpotent
            (isNilpotent_restrict_maxGenEigenspace f μ) m
        have h0_eq : jordanBlockCount (f - μ • 1) 0 = kerPowDim (f - μ • 1) 1 := by
          simp [jordanBlockCount_eq_sub, kerPowDim_zero]
        exact (hb_le.trans_eq h0_eq).trans (hd μ)
    _ = (∑ μ ∈ S, ∑ m ∈ Finset.range (Module.finrank E V),
          jordanBlockCount (f - μ • 1) m) * d := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = Module.finrank E V * d := by rw [hsum_b]

/-- **Conjugacy Criterion over an Algebraically Closed Field**: two endomorphisms `f₁, f₂` with
identical kernel power dimensions `kerPowDim (f₁ - μ • 1) m = kerPowDim (f₂ - μ • 1) m` for all
`μ : E` and `m : ℕ` are conjugate. -/
theorem endConjugate_of_kerPowDim_eq {E V₁ V₂ : Type*} [Field E] [IsAlgClosed E]
    [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
    [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
    {f₁ : Module.End E V₁} {f₂ : Module.End E V₂}
    (hdim : ∀ (μ : E) (m : ℕ), kerPowDim (f₁ - μ • 1) m = kerPowDim (f₂ - μ • 1) m) :
    EndConjugate f₁ f₂ := by
  classical
  let S := eigenvalueFinset f₁ ∪ eigenvalueFinset f₂
  have hS₁ : ∀ μ, μ ∉ S → f₁.maxGenEigenspace μ = ⊥ := fun μ hμ ↦
    maxGenEigenspace_eq_bot_of_notMem_eigenvalueFinset f₁ (fun h ↦ hμ (mem_union_left _ h))
  have hS₂ : ∀ μ, μ ∉ S → f₂.maxGenEigenspace μ = ⊥ := fun μ hμ ↦
    maxGenEigenspace_eq_bot_of_notMem_eigenvalueFinset f₂ (fun h ↦ hμ (mem_union_right _ h))
  have hloc : ∀ μ : S,
      EndConjugate ((f₁ - μ.1 • 1).restrict (mapsTo_maxGenEigenspace_sub_smul f₁ μ.1))
        ((f₂ - μ.1 • 1).restrict (mapsTo_maxGenEigenspace_sub_smul f₂ μ.1)) := fun μ ↦
    endConjugate_of_nilpotent_of_kerPowDim_eq
      (isNilpotent_restrict_maxGenEigenspace f₁ μ.1)
      (isNilpotent_restrict_maxGenEigenspace f₂ μ.1)
      (fun m ↦ by
        rw [← kerPowDim_eq_kerPowDim_restrict_maxGenEigenspace,
          ← kerPowDim_eq_kerPowDim_restrict_maxGenEigenspace, hdim μ.1 m])
  choose eμ heμ using hloc
  let eProd : (∀ μ : S, f₁.maxGenEigenspace μ.1) ≃ₗ[E] (∀ μ : S, f₂.maxGenEigenspace μ.1) :=
    LinearEquiv.piCongrRight eμ
  let e : V₁ ≃ₗ[E] V₂ :=
    (primaryDecompositionEquiv f₁ S hS₁).symm.trans
      (eProd.trans (primaryDecompositionEquiv f₂ S hS₂))
  refine ⟨e, ?_⟩
  ext x
  let w := (primaryDecompositionEquiv f₁ S hS₁).symm x
  have hx : x = primaryDecompositionEquiv f₁ S hS₁ w :=
    ((primaryDecompositionEquiv f₁ S hS₁).apply_symm_apply x).symm
  have hf_maps₁ : ∀ μ : S, ∀ y ∈ f₁.maxGenEigenspace μ.1, f₁ y ∈ f₁.maxGenEigenspace μ.1 :=
    fun μ ↦ mapsTo_maxGenEigenspace_of_comm rfl μ.1
  have hf₁_eq : f₁ (primaryDecompositionEquiv f₁ S hS₁ w) =
      primaryDecompositionEquiv f₁ S hS₁ (fun μ ↦ ⟨f₁ (w μ).1, hf_maps₁ μ _ (w μ).2⟩) := by
    rw [primaryDecompositionEquiv_apply, primaryDecompositionEquiv_apply, map_sum]
  rw [hx, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hf₁_eq]
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, eProd]
  rw [primaryDecompositionEquiv_apply, primaryDecompositionEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [LinearEquiv.piCongrRight_apply]
  have h1 := congrArg (fun φ ↦ (φ (w μ)).1) (heμ μ)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.restrict_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at h1
  have hsub : (eμ μ ⟨f₁ (w μ).1, hf_maps₁ μ _ (w μ).2⟩).1 - μ.1 • (eμ μ (w μ)).1 =
      f₂ (eμ μ (w μ)).1 - μ.1 • (eμ μ (w μ)).1 := by
    have hlin : (eμ μ ⟨f₁ (w μ).1 - μ.1 • (w μ).1,
        mapsTo_maxGenEigenspace_sub_smul f₁ μ.1 _ (w μ).2⟩).1 =
        (eμ μ ⟨f₁ (w μ).1, hf_maps₁ μ _ (w μ).2⟩).1 - μ.1 • (eμ μ (w μ)).1 := by
      have heq : (⟨f₁ (w μ).1 - μ.1 • (w μ).1,
          mapsTo_maxGenEigenspace_sub_smul f₁ μ.1 _ (w μ).2⟩ : f₁.maxGenEigenspace μ.1) =
          ⟨f₁ (w μ).1, hf_maps₁ μ _ (w μ).2⟩ - μ.1 • w μ := rfl
      rw [heq, map_sub, map_smul]; rfl
    rw [← hlin]; exact h1
  exact sub_left_inj.mp hsub

/-! ### 2. Range-Restriction Jordan Shift Theorem -/

/-- `T` preserves `LinearMap.range (T - c • 1)`. -/
theorem mapsTo_range_sub_smul {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (T : Module.End E V) (c : E) :
    ∀ x ∈ LinearMap.range (T - c • 1), T x ∈ LinearMap.range (T - c • 1) := by
  rintro _ ⟨y, rfl⟩
  refine ⟨T y, ?_⟩
  simp [Module.End.one_eq_id, map_sub, map_smul]

theorem kerPowDim_restrict_range_ne {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (T : Module.End E V) {c μ : E} (hne : μ ≠ c) (m : ℕ) :
    kerPowDim ((T.restrict (mapsTo_range_sub_smul T c)) - μ • 1) m =
      kerPowDim (T - μ • 1) m := by
  let R := LinearMap.range (T - c • 1)
  let TR : Module.End E R := T.restrict (mapsTo_range_sub_smul T c)
  have hpow : ∀ (k : ℕ) (x : R), (((TR - μ • 1) ^ k) x).1 = ((T - μ • 1) ^ k) x.1 := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      simp only [pow_succ, mul_apply_eq_comp, ih, TR, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self, AddSubgroupClass.coe_sub, SetLike.val_smul,
        LinearMap.restrict_apply]
  have hsub_range : LinearMap.ker ((T - μ • 1) ^ m) ≤ R := by
    let K := LinearMap.ker ((T - μ • 1) ^ m)
    have hK_maps : ∀ x ∈ K, (T - c • 1) x ∈ K := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hcomm : (T - μ • 1) * (T - c • 1) = (T - c • 1) * (T - μ • 1) := by
        ext y
        simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
          one_apply_eq_self, map_sub, map_smul, smul_sub, smul_comm μ c]
        abel
      have hpow_c : ∀ r : ℕ, (T - μ • 1) ^ r * (T - c • 1) = (T - c • 1) * (T - μ • 1) ^ r := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          calc (T - μ • 1) ^ (r + 1) * (T - c • 1)
              = (T - μ • 1) ^ r * ((T - μ • 1) * (T - c • 1)) := by rw [pow_succ, mul_assoc]
            _ = (T - μ • 1) ^ r * ((T - c • 1) * (T - μ • 1)) := by rw [hcomm]
            _ = ((T - μ • 1) ^ r * (T - c • 1)) * (T - μ • 1) := by rw [← mul_assoc]
            _ = ((T - c • 1) * (T - μ • 1) ^ r) * (T - μ • 1) := by rw [ih]
            _ = (T - c • 1) * (T - μ • 1) ^ (r + 1) := by rw [pow_succ, mul_assoc]
      have h1 := congrArg (fun g ↦ g x) (hpow_c m)
      simpa [mul_apply_eq_comp, hx] using h1
    let gK : Module.End E K := (T - c • 1).restrict hK_maps
    have hginj : Function.Injective gK := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hx0 : T x.1 = c • x.1 := by
        have := congrArg Subtype.val hx
        simpa [gK, sub_eq_zero] using this
      have hpow_x : ∀ r : ℕ, ((T - μ • 1) ^ r) x.1 = (c - μ) ^ r • x.1 := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply,
            LinearMap.smul_apply, one_apply_eq_self, hx0, ← sub_smul, smul_smul, pow_succ]
      have hkm : (c - μ) ^ m • x.1 = 0 := by
        rw [← hpow_x m]; exact LinearMap.mem_ker.mp x.2
      have hcm : (c - μ) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hne.symm)
      exact Subtype.ext ((smul_eq_zero.mp hkm).resolve_left hcm)
    have hgsurj : Function.Surjective gK := LinearMap.injective_iff_surjective.mp hginj
    intro x hx
    obtain ⟨y, hy⟩ := hgsurj ⟨x, hx⟩
    exact ⟨y.1, congrArg Subtype.val hy⟩
  let e : LinearMap.ker ((TR - μ • 1) ^ m) ≃ₗ[E] LinearMap.ker ((T - μ • 1) ^ m) :=
    { toFun := fun x ↦ ⟨x.1.1, by
        rw [LinearMap.mem_ker, ← hpow]; exact congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩
      invFun := fun y ↦ ⟨⟨y.1, hsub_range y.2⟩, by
        rw [LinearMap.mem_ker]; apply Subtype.ext; rw [hpow]; exact LinearMap.mem_ker.mp y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e.finrank_eq

theorem kerPowDim_restrict_range_eq {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (T : Module.End E V) (c : E) (m : ℕ) :
    kerPowDim ((T.restrict (mapsTo_range_sub_smul T c)) - c • 1) m + kerPowDim (T - c • 1) 1 =
      kerPowDim (T - c • 1) (m + 1) := by
  let N := T - c • 1
  let R := LinearMap.range N
  let TR : Module.End E R := T.restrict (mapsTo_range_sub_smul T c)
  have hpow : ∀ (k : ℕ) (x : R), (((TR - c • 1) ^ k) x).1 = (N ^ k) x.1 := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      simp only [pow_succ, mul_apply_eq_comp, ih, TR, N, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self, AddSubgroupClass.coe_sub, SetLike.val_smul,
        LinearMap.restrict_apply]
  let φ : LinearMap.ker (N ^ (m + 1)) →ₗ[E] LinearMap.ker ((TR - c • 1) ^ m) :=
    { toFun := fun x ↦ ⟨⟨N x.1, LinearMap.mem_range_self N x.1⟩, by
        rw [LinearMap.mem_ker]; apply Subtype.ext; rw [hpow, ← mul_apply_eq_comp, ← pow_succ]
        exact LinearMap.mem_ker.mp x.2⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨⟨_, ⟨x, rfl⟩⟩, hy⟩
    refine ⟨⟨x, ?_⟩, rfl⟩
    rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp]
    have hy' : (((TR - c • 1) ^ m) ⟨N x, LinearMap.mem_range_self N x⟩).1 = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hy)
    rwa [hpow] at hy'
  have hker_φ : LinearMap.ker φ ≃ₗ[E] LinearMap.ker (N ^ 1) :=
    { toFun := fun x ↦ ⟨x.1.1, by
        rw [LinearMap.mem_ker, pow_one]
        exact congrArg (fun z ↦ z.1.1) (LinearMap.mem_ker.mp x.2)⟩
      invFun := fun y ↦ ⟨⟨y.1, by
          rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp]
          have hy : N y.1 = 0 := by simpa [pow_one] using LinearMap.mem_ker.mp y.2
          rw [hy, map_zero]⟩, by
        rw [LinearMap.mem_ker]; apply Subtype.ext; apply Subtype.ext
        simpa [φ, pow_one] using LinearMap.mem_ker.mp y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, hker_φ.finrank_eq] at hrn
  exact hrn

private lemma sum_jordanBlockCount_sq_eq_of_le {E U : Type*} [Field E]
    [AddCommGroup U] [Module E U] [FiniteDimensional E U]
    (T : Module.End E U) {M : ℕ} (hM : Module.finrank E U ≤ M) (μ : E) :
    ∑ m ∈ Finset.range (Module.finrank E U), (jordanBlockCount (T - μ • 1) m) ^ 2 =
    ∑ m ∈ Finset.range M, (jordanBlockCount (T - μ • 1) m) ^ 2 := by
  refine Finset.sum_subset (Finset.range_mono hM) fun m _ hm ↦ ?_
  have hge : Module.finrank E U ≤ m := by simp only [mem_range] at hm; omega
  rw [jordanBlockCount_eq_zero_of_ge_finrank T μ hge, zero_pow two_ne_zero]

/-- **Range-Restriction Jordan Shift Theorem**:
suppose `F : Module.End E W` (`dim W = r'`) and `g : Module.End E V` (`dim V = r`), `c₁ ≠ c₂`,
and `F` restricted to `range(F - c₁ • 1)` is conjugate to `g` restricted to `range(g - c₂ • 1)`.
Then:
1. Every Jordan block count `jordanBlockCount (F - μ • 1) m` is explicitly determined by
   `jordanBlockCount (g - · • 1) ·` together with `r, r', c₁, c₂`;
2. Over an algebraically closed field `E`, the exact centralizer dimension shift is
   $$\dim_E Z(F) - \dim_E Z(g) = (r' - r + d)^2 - d^2$$
   where $d = \dim_E \ker(g - c_2 I)$. -/
theorem range_shift_jordan_invariants {E W V : Type*} [Field E] [IsAlgClosed E]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    {F : Module.End E W} {g : Module.End E V} {c₁ c₂ : E} (hne : c₁ ≠ c₂)
    (hconj : EndConjugate (F.restrict (mapsTo_range_sub_smul F c₁))
      (g.restrict (mapsTo_range_sub_smul g c₂))) :
    (∀ (μ : E), μ ≠ c₁ → μ ≠ c₂ → ∀ m,
      jordanBlockCount (F - μ • 1) m = jordanBlockCount (g - μ • 1) m) ∧
    (∀ m, jordanBlockCount (F - c₂ • 1) m = jordanBlockCount (g - c₂ • 1) (m + 1)) ∧
    (∀ m, jordanBlockCount (F - c₁ • 1) (m + 1) = jordanBlockCount (g - c₁ • 1) m) ∧
    (jordanBlockCount (F - c₁ • 1) 0 + Module.finrank E V =
      Module.finrank E W + jordanBlockCount (g - c₂ • 1) 0) ∧
    ((Module.finrank E (endCentralizer F) : ℤ) - (Module.finrank E (endCentralizer g) : ℤ) =
      ((Module.finrank E W : ℤ) - (Module.finrank E V : ℤ) +
        (kerPowDim (g - c₂ • 1) 1 : ℤ)) ^ 2 - (kerPowDim (g - c₂ • 1) 1 : ℤ) ^ 2) := by
  classical
  have hFR : ∀ (μ : E) (m : ℕ),
      kerPowDim (F.restrict (mapsTo_range_sub_smul F c₁) - μ • 1) m =
      kerPowDim (g.restrict (mapsTo_range_sub_smul g c₂) - μ • 1) m :=
    fun μ m ↦ (hconj.shift μ).kerPowDim_eq m
  have hb_ne : ∀ (μ : E), μ ≠ c₁ → μ ≠ c₂ → ∀ m,
      jordanBlockCount (F - μ • 1) m = jordanBlockCount (g - μ • 1) m := by
    intro μ h1 h2 m
    simp only [jordanBlockCount_eq_sub, ← kerPowDim_restrict_range_ne F h1,
      ← kerPowDim_restrict_range_ne g h2, hFR]
  have hb_c2 : ∀ m, jordanBlockCount (F - c₂ • 1) m = jordanBlockCount (g - c₂ • 1) (m + 1) := by
    intro m
    have h1 := kerPowDim_restrict_range_eq g c₂ m
    have h2 := kerPowDim_restrict_range_eq g c₂ (m + 1)
    have h3 := kerPowDim_restrict_range_ne F hne.symm m
    have h4 := kerPowDim_restrict_range_ne F hne.symm (m + 1)
    have hr1 := hFR c₂ m
    have hr2 := hFR c₂ (m + 1)
    simp only [jordanBlockCount_eq_sub]
    omega
  have hb_c1_succ : ∀ m,
      jordanBlockCount (F - c₁ • 1) (m + 1) = jordanBlockCount (g - c₁ • 1) m := by
    intro m
    have h1 := kerPowDim_restrict_range_eq F c₁ m
    have h2 := kerPowDim_restrict_range_eq F c₁ (m + 1)
    have h3 := kerPowDim_restrict_range_ne g hne m
    have h4 := kerPowDim_restrict_range_ne g hne (m + 1)
    have hr1 := hFR c₁ m
    have hr2 := hFR c₁ (m + 1)
    simp only [jordanBlockCount_eq_sub]
    omega
  have hb_c1_zero :
      jordanBlockCount (F - c₁ • 1) 0 + Module.finrank E V =
        Module.finrank E W + jordanBlockCount (g - c₂ • 1) 0 := by
    obtain ⟨e, _⟩ := hconj
    have hdimR : Module.finrank E (LinearMap.range (F - c₁ • 1)) =
        Module.finrank E (LinearMap.range (g - c₂ • 1)) := e.finrank_eq
    have hrnF := LinearMap.finrank_range_add_finrank_ker (F - c₁ • 1)
    have hrng := LinearMap.finrank_range_add_finrank_ker (g - c₂ • 1)
    have hF0 : jordanBlockCount (F - c₁ • 1) 0 = Module.finrank E (LinearMap.ker (F - c₁ • 1)) := by
      rw [jordanBlockCount_eq_sub, kerPowDim_zero, Nat.sub_zero, kerPowDim_eq_finrank_ker, pow_one]
    have hg0 : jordanBlockCount (g - c₂ • 1) 0 = Module.finrank E (LinearMap.ker (g - c₂ • 1)) := by
      rw [jordanBlockCount_eq_sub, kerPowDim_zero, Nat.sub_zero, kerPowDim_eq_finrank_ker, pow_one]
    omega
  refine ⟨hb_ne, hb_c2, hb_c1_succ, hb_c1_zero, ?_⟩
  let S : Finset E := ({c₁, c₂} : Finset E) ∪ eigenvalueFinset F ∪ eigenvalueFinset g
  have hS_F : ∀ μ, μ ∉ S → F.maxGenEigenspace μ = ⊥ := fun μ hμ ↦
    maxGenEigenspace_eq_bot_of_notMem_eigenvalueFinset F
      (fun h ↦ hμ (mem_union_left _ (mem_union_right _ h)))
  have hS_g : ∀ μ, μ ∉ S → g.maxGenEigenspace μ = ⊥ := fun μ hμ ↦
    maxGenEigenspace_eq_bot_of_notMem_eigenvalueFinset g
      (fun h ↦ hμ (mem_union_right _ h))
  let M := max (Module.finrank E W) (Module.finrank E V) + 1
  rw [finrank_endCentralizer_eq_sum F S hS_F, finrank_endCentralizer_eq_sum g S hS_g]
  have hF_ext :
      ∑ μ ∈ S, ∑ m ∈ Finset.range (Module.finrank E W), (jordanBlockCount (F - μ • 1) m) ^ 2 =
      ∑ μ ∈ S, ∑ m ∈ Finset.range M, (jordanBlockCount (F - μ • 1) m) ^ 2 :=
    Finset.sum_congr rfl fun μ _ ↦ sum_jordanBlockCount_sq_eq_of_le F (by omega) μ
  have hg_ext :
      ∑ μ ∈ S, ∑ m ∈ Finset.range (Module.finrank E V), (jordanBlockCount (g - μ • 1) m) ^ 2 =
      ∑ μ ∈ S, ∑ m ∈ Finset.range M, (jordanBlockCount (g - μ • 1) m) ^ 2 :=
    Finset.sum_congr rfl fun μ _ ↦ sum_jordanBlockCount_sq_eq_of_le g (by omega) μ
  rw [hF_ext, hg_ext]
  have hc₁_S : c₁ ∈ S := mem_union_left _ (mem_union_left _ (by simp))
  have hc₂_S : c₂ ∈ S := mem_union_left _ (mem_union_left _ (by simp))
  let S' := (S.erase c₁).erase c₂
  have hS_split : ∀ (φ : E → ℕ),
      ∑ μ ∈ S, φ μ = φ c₁ + φ c₂ + ∑ μ ∈ S', φ μ := by
    intro φ
    rw [← Finset.add_sum_erase S φ hc₁_S,
      ← Finset.add_sum_erase (S.erase c₁) φ (mem_erase.mpr ⟨hne.symm, hc₂_S⟩)]
    ring
  rw [hS_split, hS_split]
  have hS'_eq :
      ∑ μ ∈ S', ∑ m ∈ Finset.range M, (jordanBlockCount (F - μ • 1) m) ^ 2 =
      ∑ μ ∈ S', ∑ m ∈ Finset.range M, (jordanBlockCount (g - μ • 1) m) ^ 2 := by
    refine Finset.sum_congr rfl fun μ hμ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have h2 : μ ≠ c₂ := (mem_erase.mp hμ).1
    have h1 : μ ≠ c₁ := (mem_erase.mp (mem_erase.mp hμ).2).1
    rw [hb_ne μ h1 h2 m]
  have hc₁_sum :
      ∑ m ∈ Finset.range M, (jordanBlockCount (F - c₁ • 1) m) ^ 2 =
      (jordanBlockCount (F - c₁ • 1) 0) ^ 2 +
        ∑ m ∈ Finset.range M, (jordanBlockCount (g - c₁ • 1) m) ^ 2 := by
    have hMpos : M = (M - 1) + 1 := by omega
    conv_lhs => rw [hMpos, Finset.sum_range_succ']
    have htail :
        ∑ m ∈ Finset.range (M - 1), (jordanBlockCount (F - c₁ • 1) (m + 1)) ^ 2 =
        ∑ m ∈ Finset.range M, (jordanBlockCount (g - c₁ • 1) m) ^ 2 := by
      have hcong :
          ∑ m ∈ Finset.range (M - 1), (jordanBlockCount (F - c₁ • 1) (m + 1)) ^ 2 =
          ∑ m ∈ Finset.range (M - 1), (jordanBlockCount (g - c₁ • 1) m) ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ by rw [hb_c1_succ m]
      rw [hcong]
      conv_rhs => rw [hMpos, Finset.sum_range_succ]
      have h0 : jordanBlockCount (g - c₁ • 1) (M - 1) = 0 :=
        jordanBlockCount_eq_zero_of_ge_finrank g c₁ (by omega)
      rw [h0, zero_pow two_ne_zero, add_zero]
    rw [htail, add_comm]
  have hc₂_sum :
      (jordanBlockCount (g - c₂ • 1) 0) ^ 2 +
        ∑ m ∈ Finset.range M, (jordanBlockCount (F - c₂ • 1) m) ^ 2 =
      ∑ m ∈ Finset.range M, (jordanBlockCount (g - c₂ • 1) m) ^ 2 := by
    have hMpos : M = (M - 1) + 1 := by omega
    conv_rhs => rw [hMpos, Finset.sum_range_succ']
    have htail :
        ∑ m ∈ Finset.range M, (jordanBlockCount (F - c₂ • 1) m) ^ 2 =
        ∑ m ∈ Finset.range (M - 1), (jordanBlockCount (g - c₂ • 1) (m + 1)) ^ 2 := by
      conv_lhs => rw [hMpos, Finset.sum_range_succ]
      have h0 : jordanBlockCount (F - c₂ • 1) (M - 1) = 0 :=
        jordanBlockCount_eq_zero_of_ge_finrank F c₂ (by omega)
      rw [h0, zero_pow two_ne_zero, add_zero]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hb_c2 m]
    rw [htail, add_comm]
  have hd_eq : kerPowDim (g - c₂ • 1) 1 = jordanBlockCount (g - c₂ • 1) 0 := by
    simp [jordanBlockCount_eq_sub, kerPowDim_zero]
  rw [hd_eq, hS'_eq, hc₁_sum]
  have hbc1Z :
      (jordanBlockCount (F - c₁ • 1) 0 : ℤ) =
        (Module.finrank E W : ℤ) - (Module.finrank E V : ℤ) +
          (jordanBlockCount (g - c₂ • 1) 0 : ℤ) := by omega
  have hc₂Z :
      (∑ m ∈ Finset.range M, ((jordanBlockCount (F - c₂ • 1) m : ℤ)) ^ 2) =
        (∑ m ∈ Finset.range M, ((jordanBlockCount (g - c₂ • 1) m : ℤ)) ^ 2) -
          (jordanBlockCount (g - c₂ • 1) 0 : ℤ) ^ 2 := by
    have h := congrArg (Nat.cast (R := ℤ)) hc₂_sum
    push_cast at h
    linarith
  push_cast
  rw [hc₂Z, hbc1Z]
  ring

end PaperLib.AlgebraicGeometry.PerverseSheaves
