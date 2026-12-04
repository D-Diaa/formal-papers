module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticReduction

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.LocalField.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

/-!
# $S$-Arithmetic Siegel Sets and Finite Covolume over Principal Ideal Domains

This module proves that when the ring of $S$-integers $\mathcal{O}_{F, S}$ of a number field $F$
(with $S$ finite and containing all archimedean places) is a principal ideal domain, the
$S$-integral subgroup $\mathrm{PGL}_n(\mathcal{O}_{F, S}) \le \mathrm{PGL}_n(F_S)$ admits a
finite-Haar-measure $S$-arithmetic Siegel covering set and is therefore a finite-covolume
$S$-arithmetic lattice for every $n \ge 1$.

## Main declarations

- `Dynamics.elemTransvectionGL`: elementary upper-unitriangular transvection $I + r E_{a,b}$.
- `Dynamics.nonarchSiegelPGL`: compact non-archimedean Siegel factor $K_p \cdot A_p(R_u) \cdot K_p$
  in $\mathrm{PGL}_n(F_p)$.
- `Dynamics.sArithmeticSiegelFactor`, `Dynamics.sArithmeticSiegelSet`: unified local and global
  $S$-arithmetic Siegel sets in $\mathrm{PGL}_n(F_S)$.
- `Dynamics.exists_sArithmeticSiegel_cover_of_isPrincipalIdealRing`: Siegel covering theorem
  $\mathrm{PGL}_n(\mathcal{O}_{F, S}) \cdot \Omega = \mathrm{PGL}_n(F_S)$ when $\mathcal{O}_{F, S}$
  is a PID.
- `Dynamics.isMeasureLattice_sIntegralPGLSubgroup_of_isPrincipalIdealRing`:
  $\mathrm{PGL}_n(\mathcal{O}_{F, S})$ is a finite-covolume measure lattice for every Borel Haar
  measure when $\mathcal{O}_{F, S}$ is a PID.
- `Dynamics.isSArithmeticLatticePGL_of_isPrincipalIdealRing`: PID case of Borel's theorem.
-/

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology ValuativeRel
open scoped ENNReal Matrix MatrixGroups Pointwise

namespace Dynamics

@[expose] public section

/-! ### 1. Elementary transvections and $S$-arithmetic Siegel sets -/

section SiegelDefs

/-- Elementary upper-unitriangular transvection $I + r E_{a, b} \in \mathrm{GL}_n(R)$ for
$a < b$. -/
def elemTransvectionGL {R : Type*} [CommRing R] {n : ℕ} {a b : Fin n} (hab : a < b) (r : R) :
    GL (Fin n) R where
  val := 1 + Matrix.single a b r
  inv := 1 + Matrix.single a b (-r)
  val_inv := by
    have hne : a ≠ b := hab.ne
    have hmul : Matrix.single a b r * Matrix.single a b (-r) = (0 : Matrix (Fin n) (Fin n) R) := by
      ext i j
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [Matrix.single_apply, mul_ite, mul_zero, ite_mul, zero_mul]
      split_ifs with h1 h2
      · exact absurd (h1.1.trans h2.2.symm) hne
      · rfl
      · rfl
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hmul, add_zero, add_assoc]
    have hneg : Matrix.single a b (-r) + Matrix.single a b r = 0 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.single_apply, Matrix.zero_apply]
      split_ifs <;> simp
    rw [hneg, add_zero]
  inv_val := by
    have hne : a ≠ b := hab.ne
    have hmul : Matrix.single a b (-r) * Matrix.single a b r = (0 : Matrix (Fin n) (Fin n) R) := by
      ext i j
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [Matrix.single_apply, mul_ite, mul_zero, ite_mul, zero_mul]
      split_ifs with h1 h2
      · exact absurd (h1.1.trans h2.2.symm) hne
      · rfl
      · rfl
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hmul, add_zero, add_assoc]
    have hneg : Matrix.single a b r + Matrix.single a b (-r) = 0 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.single_apply, Matrix.zero_apply]
      split_ifs <;> simp
    rw [hneg, add_zero]

@[simp] lemma coe_elemTransvectionGL {R : Type*} [CommRing R] {n : ℕ} {a b : Fin n}
    (hab : a < b) (r : R) :
    (elemTransvectionGL hab r : Matrix (Fin n) (Fin n) R) = 1 + Matrix.single a b r := rfl

/-- Bounded diagonal shell in $\mathrm{GL}_n(F_p)$: diagonal matrices whose entries satisfy
$e^{-R_u} \le \|d_i\|_p \le e^{R_u}$. -/
noncomputable def nonarchDiagShell {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) (n : ℕ) (R_u : ℝ) :
    Set (GL (Fin n) (p.adicCompletion F)) :=
  { g | ∃ d : Fin n → (p.adicCompletion F)ˣ,
    (∀ i, Real.exp (-R_u) ≤ ‖(d i : p.adicCompletion F)‖ ∧
      ‖(d i : p.adicCompletion F)‖ ≤ Real.exp R_u) ∧
    g = TauCeti.diagGL d }

@[simp] lemma mem_nonarchDiagShell_iff {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) (n : ℕ) (R_u : ℝ)
    (g : GL (Fin n) (p.adicCompletion F)) :
    g ∈ nonarchDiagShell p n R_u ↔
      ∃ d : Fin n → (p.adicCompletion F)ˣ,
        (∀ i, Real.exp (-R_u) ≤ ‖(d i : p.adicCompletion F)‖ ∧
          ‖(d i : p.adicCompletion F)‖ ≤ Real.exp R_u) ∧
        g = TauCeti.diagGL d := Iff.rfl

/-- Compact non-archimedean Siegel factor in $\mathrm{PGL}_n(F_p)$, defined as the projective image
of $K_p \cdot A_p(R_u) \cdot K_p$. -/
noncomputable def nonarchSiegelPGL {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) (n : ℕ) (R_u : ℝ) :
    Set PGL(n, p.adicCompletion F) :=
  Matrix.ProjGenLinGroup.mk ''
    ((glIntSubgroup (p.adicCompletion F) n : Set (GL (Fin n) (p.adicCompletion F))) *
      nonarchDiagShell p n R_u *
      (glIntSubgroup (p.adicCompletion F) n : Set (GL (Fin n) (p.adicCompletion F))))

@[simp] lemma mem_nonarchSiegelPGL_iff {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) (n : ℕ) (R_u : ℝ)
    (x : PGL(n, p.adicCompletion F)) :
    x ∈ nonarchSiegelPGL p n R_u ↔
      ∃ g ∈ (glIntSubgroup (p.adicCompletion F) n : Set (GL (Fin n) (p.adicCompletion F))) *
          nonarchDiagShell p n R_u *
          (glIntSubgroup (p.adicCompletion F) n : Set (GL (Fin n) (p.adicCompletion F))),
        Matrix.ProjGenLinGroup.mk g = x := Iff.rfl

/-- Local $S$-arithmetic Siegel factor at a place $v$ of $F$: an archimedean Siegel set at each
infinite place and a compact double-coset shell at each finite place. -/
noncomputable def sArithmeticSiegelFactor {F : Type*} [Field F] [NumberField F]
    (c₀ M R_u : ℝ) (n : ℕ) :
    (v : NumberFieldPlace F) → Set PGL(n, NumberFieldCompletion F v)
  | .inl w => siegelSetPGLInfinitePlace w n c₀ M
  | .inr p => nonarchSiegelPGL p n R_u

@[simp] lemma sArithmeticSiegelFactor_inl {F : Type*} [Field F] [NumberField F]
    (c₀ M R_u : ℝ) (n : ℕ) (w : InfinitePlace F) :
    sArithmeticSiegelFactor c₀ M R_u n (.inl w) = siegelSetPGLInfinitePlace w n c₀ M := rfl

@[simp] lemma sArithmeticSiegelFactor_inr {F : Type*} [Field F] [NumberField F]
    (c₀ M R_u : ℝ) (n : ℕ) (p : HeightOneSpectrum (RingOfIntegers F)) :
    sArithmeticSiegelFactor c₀ M R_u n (.inr p) = nonarchSiegelPGL p n R_u := rfl

/-- Global $S$-arithmetic Siegel set in $\mathrm{PGL}_n(F_S)$. -/
noncomputable def sArithmeticSiegelSet (F : Type*) [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F)) (n : ℕ) (c₀ M R_u : ℝ) :
    Set (SArithmeticPGL n F S) :=
  Set.univ.pi fun v : S ↦ sArithmeticSiegelFactor c₀ M R_u n v.1

@[simp] lemma mem_sArithmeticSiegelSet_iff {F : Type*} [Field F] [NumberField F]
    {S : Finset (NumberFieldPlace F)} {n : ℕ} {c₀ M R_u : ℝ} {g : SArithmeticPGL n F S} :
    g ∈ sArithmeticSiegelSet F S n c₀ M R_u ↔
      ∀ v : S, g v ∈ sArithmeticSiegelFactor c₀ M R_u n v.1 :=
  Set.mem_univ_pi

end SiegelDefs

end

public section

/-! ### 2. Unipotent entry sweep and matrix helpers -/

section UnipotentSweep

private lemma elemTransvectionGL_mem_upperUnitriangularGroup {R : Type*} [CommRing R] {n : ℕ}
    {a b : Fin n} (hab : a < b) (r : R) :
    elemTransvectionGL hab r ∈ TauCeti.upperUnitriangularGroup (Fin n) R := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def,
    coe_elemTransvectionGL]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [id_eq] at hij
    have hne : i ≠ j := hij.ne'
    have hnot : ¬ (a = i ∧ b = j) := by
      rintro ⟨rfl, rfl⟩
      exact absurd hij (not_lt.mpr hab.le)
    simp [Matrix.one_apply_ne hne, hnot]
  · have hnot : ¬ (a = i ∧ b = i) := by
      rintro ⟨rfl, h⟩
      exact hab.ne h.symm
    simp [hnot]

private lemma map_elemTransvectionGL {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) {a b : Fin n} (hab : a < b) (r : R) :
    Matrix.GeneralLinearGroup.map f (elemTransvectionGL hab r) =
      elemTransvectionGL hab (f r) := by
  apply Units.ext
  ext i j
  rw [Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, coe_elemTransvectionGL,
    coe_elemTransvectionGL]
  simp only [Matrix.add_apply, map_add, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

private lemma mul_elemTransvectionGL_apply {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) {a b : Fin n} (hab : a < b) (r : R) (i j : Fin n) :
    (M * (elemTransvectionGL hab r : Matrix (Fin n) (Fin n) R)) i j =
      M i j + if j = b then M i a * r else 0 := by
  rw [coe_elemTransvectionGL, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  by_cases hjb : j = b
  · subst hjb
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka
      simp [hka.symm]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · simp only [hjb, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Ne.symm hjb]

private lemma conj_diagGL_mem_upperUnitriangularGroup {K : Type*} [Field K] {n : ℕ}
    (d : Fin n → Kˣ) {u : GL (Fin n) K}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) K) :
    (TauCeti.diagGL d)⁻¹ * u * TauCeti.diagGL d ∈ TauCeti.upperUnitriangularGroup (Fin n) K := by
  have hu' := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  have hinv : (((TauCeti.diagGL d)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal (fun i ↦ (d i : K)⁻¹) := by
    rw [← map_inv TauCeti.diagGL, TauCeti.diagGL_coe]
    congr 1
    funext i
    simp
  have hentry (i j : Fin n) :
      (((TauCeti.diagGL d)⁻¹ * u * TauCeti.diagGL d : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
        i j = (d i : K)⁻¹ * (u : Matrix (Fin n) (Fin n) K) i j * (d j : K) := by
    rw [Units.val_mul, Units.val_mul, hinv, TauCeti.diagGL_coe, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [id_eq] at hij
    rw [hentry, hu'.isUpperTriangular hij, mul_zero, zero_mul]
  · rw [hentry, hu'.apply_diag i, mul_one, inv_mul_cancel₀ (d i).ne_zero]

private lemma upperUnitriangular_mem_glIntSubgroup_of_entries {K : Type*} [Field K]
    [ValuativeRel K] {n : ℕ} {u : GL (Fin n) K}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) K)
    (hmem : ∀ i j : Fin n, i < j → (u : Matrix (Fin n) (Fin n) K) i j ∈ 𝒪[K]) :
    u ∈ glIntSubgroup K n := by
  have hu' := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  have hall : ∀ i j : Fin n, (u : Matrix (Fin n) (Fin n) K) i j ∈ 𝒪[K] := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hmem i j hij
    · rw [hu'.apply_diag i]; exact one_mem _
    · rw [hu'.isUpperTriangular hji]; exact zero_mem _
  let M : Matrix (Fin n) (Fin n) 𝒪[K] :=
    Matrix.of fun i j ↦ ⟨(u : Matrix (Fin n) (Fin n) K) i j, hall i j⟩
  have hM_tri : M.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hij ↦ Subtype.ext ?_, fun i ↦ Subtype.ext ?_⟩
    · exact hu'.isUpperTriangular hij
    · exact hu'.apply_diag i
  let gInt : GL (Fin n) 𝒪[K] := hM_tri.toGL
  have hmap_eq : Matrix.GeneralLinearGroup.map (algebraMap 𝒪[K] K) gInt = u := by
    apply Units.ext
    ext i j
    rw [Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, hM_tri.coe_toGL]
    rfl
  refine ⟨hall, fun i j ↦ ?_⟩
  have hinv_eq : (u⁻¹ : GL (Fin n) K) =
      Matrix.GeneralLinearGroup.map (algebraMap 𝒪[K] K) gInt⁻¹ := by
    rw [← hmap_eq, map_inv]
  rw [hinv_eq, Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply]
  exact (((gInt⁻¹ : GL (Fin n) 𝒪[K]) : Matrix (Fin n) (Fin n) 𝒪[K]) i j).2

private def goodEntryAt {F : Type*} [Field F] [NumberField F] (C_inf : ℝ) :
    (v : NumberFieldPlace F) → NumberFieldCompletion F v → Prop
  | .inl w => fun (x : w.Completion) ↦ ‖x‖ ≤ C_inf
  | .inr p => fun (x : p.adicCompletion F) ↦ x ∈ 𝒪[p.adicCompletion F]

private def glAtInf {F : Type*} [Field F] [NumberField F] {S : Finset (NumberFieldPlace F)}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S) {n : ℕ}
    (h : ∀ v : S, GL (Fin n) (NumberFieldCompletion F v.1)) (w : InfinitePlace F) :
    GL (Fin n) w.Completion :=
  h ⟨.inl w, hS w⟩

private def glAtFin {F : Type*} [Field F] [NumberField F] {S : Finset (NumberFieldPlace F)}
    {n : ℕ} (h : ∀ v : S, GL (Fin n) (NumberFieldCompletion F v.1))
    (p : finitePlacesFinset S) : GL (Fin n) (p.1.adicCompletion F) :=
  h ⟨.inr p.1, mem_finitePlacesFinset.mp p.2⟩

private def unitAtInf {F : Type*} [Field F] [NumberField F] {S : Finset (NumberFieldPlace F)}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    (d : ∀ v : S, (NumberFieldCompletion F v.1)ˣ) (w : InfinitePlace F) :
    w.Completionˣ :=
  d ⟨.inl w, hS w⟩

private def unitAtFin {F : Type*} [Field F] [NumberField F] {S : Finset (NumberFieldPlace F)}
    (d : ∀ v : S, (NumberFieldCompletion F v.1)ˣ) (p : finitePlacesFinset S) :
    (p.1.adicCompletion F)ˣ :=
  d ⟨.inr p.1, mem_finitePlacesFinset.mp p.2⟩

private lemma exists_sInteger_goodEntryAt {F : Type*} [Field F] [NumberField F]
    {S : Finset (NumberFieldPlace F)}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    {C_inf : ℝ}
    (happrox : ∀ a : SAdele F S,
      ∃ r : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F,
        (∀ w : InfinitePlace F,
          ‖sAdeleAtInf hS a w - algebraMap F w.Completion (r : F)‖ ≤ C_inf) ∧
        (∀ p : finitePlacesFinset S,
          sAdeleAtFin a p - algebraMap F (p.1.adicCompletion F) (r : F) ∈
            p.1.adicCompletionIntegers F))
    (a : SAdele F S) :
    ∃ r : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F,
      ∀ v : S, goodEntryAt C_inf v.1
        (a v - ((toNumberFieldCompletion F v.1).comp
          ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) r) := by
  obtain ⟨r, hinf, hfin⟩ := happrox a
  refine ⟨r, fun ⟨v, hv⟩ ↦ ?_⟩
  cases v with
  | inl w =>
    exact hinf w
  | inr p =>
    have hp : p ∈ finitePlacesFinset S := mem_finitePlacesFinset.mpr hv
    have hmem := hfin ⟨p, hp⟩
    change sAdeleAtFin a ⟨p, hp⟩ - algebraMap F (p.adicCompletion F) (r : F) ∈ 𝒪[p.adicCompletion F]
    rw [p.integer_eq_adicCompletionIntegers]
    exact hmem

private lemma sweep_column_aux {F : Type*} [Field F] [NumberField F]
    {S : Finset (NumberFieldPlace F)}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    {C_inf : ℝ}
    (happrox : ∀ a : SAdele F S,
      ∃ r : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F,
        (∀ w : InfinitePlace F,
          ‖sAdeleAtInf hS a w - algebraMap F w.Completion (r : F)‖ ≤ C_inf) ∧
        (∀ p : finitePlacesFinset S,
          sAdeleAtFin a p - algebraMap F (p.1.adicCompletion F) (r : F) ∈
            p.1.adicCompletionIntegers F))
    {n : ℕ} (b : Fin n) :
    ∀ (t : ℕ), t ≤ b.1 →
      ∀ (u : ∀ v : S, GL (Fin n) (NumberFieldCompletion F v.1)),
        (∀ v : S, u v ∈ TauCeti.upperUnitriangularGroup (Fin n) (NumberFieldCompletion F v.1)) →
        ∃ γ : GL (Fin n) ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F),
          γ ∈ TauCeti.upperUnitriangularGroup (Fin n)
              ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F) ∧
          (∀ (v : S) (i j : Fin n), j ≠ b →
            ((u v * Matrix.GeneralLinearGroup.map
              ((toNumberFieldCompletion F v.1).comp
                ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ :
              GL (Fin n) (NumberFieldCompletion F v.1)) :
                Matrix (Fin n) (Fin n) (NumberFieldCompletion F v.1)) i j =
            (u v : Matrix (Fin n) (Fin n) (NumberFieldCompletion F v.1)) i j) ∧
          (∀ (v : S) (i : Fin n), b.1 - t ≤ i.1 → i < b →
            goodEntryAt C_inf v.1
              (((u v * Matrix.GeneralLinearGroup.map
                ((toNumberFieldCompletion F v.1).comp
                  ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ :
                GL (Fin n) (NumberFieldCompletion F v.1)) :
                  Matrix (Fin n) (Fin n) (NumberFieldCompletion F v.1)) i b))
  | 0, _, u, _ =>
      ⟨1, one_mem _, fun v i j _ ↦ by simp, fun _ i hge hlt ↦ (by omega : False).elim⟩
  | t + 1, ht, u, hu => by
      let R := (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F
      let emb (v : S) : R →+* NumberFieldCompletion F v.1 :=
        (toNumberFieldCompletion F v.1).comp R.subtype
      obtain ⟨γ₁, hγ₁_mem, hγ₁_other, hγ₁_good⟩ :=
        sweep_column_aux hS happrox b t (by omega) u hu
      let u₁ (v : S) : GL (Fin n) (NumberFieldCompletion F v.1) :=
        u v * Matrix.GeneralLinearGroup.map (emb v) γ₁
      have hu₁_mem : ∀ v : S, u₁ v ∈ TauCeti.upperUnitriangularGroup (Fin n)
          (NumberFieldCompletion F v.1) := fun v ↦
        mul_mem (hu v) (by
          rw [TauCeti.UpperUnitriangularGroup.mem_iff] at hγ₁_mem ⊢
          exact hγ₁_mem.map (emb v))
      let a : Fin n := ⟨b.1 - (t + 1), by omega⟩
      have hab : a < b := Fin.mk_lt_mk.mpr (by omega)
      obtain ⟨r, hr⟩ := exists_sInteger_goodEntryAt hS happrox
        (fun v ↦ (u₁ v : Matrix (Fin n) (Fin n) (NumberFieldCompletion F v.1)) a b)
      let E : GL (Fin n) R := elemTransvectionGL hab (-r)
      have hE_mem : E ∈ TauCeti.upperUnitriangularGroup (Fin n) R :=
        elemTransvectionGL_mem_upperUnitriangularGroup hab (-r)
      refine ⟨γ₁ * E, mul_mem hγ₁_mem hE_mem, fun v i j hjb ↦ ?_, fun v i hge hlt ↦ ?_⟩
      · have hprod : u v * Matrix.GeneralLinearGroup.map (emb v) (γ₁ * E) =
            u₁ v * elemTransvectionGL hab (-(emb v r)) := by
          rw [map_mul, ← mul_assoc, map_elemTransvectionGL, map_neg]
        rw [hprod, Units.val_mul, mul_elemTransvectionGL_apply]
        simp only [hjb, ↓reduceIte, add_zero]
        exact hγ₁_other v i j hjb
      · have hprod : u v * Matrix.GeneralLinearGroup.map (emb v) (γ₁ * E) =
            u₁ v * elemTransvectionGL hab (-(emb v r)) := by
          rw [map_mul, ← mul_assoc, map_elemTransvectionGL, map_neg]
        rw [hprod, Units.val_mul, mul_elemTransvectionGL_apply]
        simp only [↓reduceIte]
        have hu₁_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp (hu₁_mem v)
        by_cases hia : i = a
        · subst hia
          rw [hu₁_tri.apply_diag a, one_mul, ← sub_eq_add_neg]
          exact hr v
        · have hai : a < i := Fin.lt_def.mpr (by
            have hne : i.1 ≠ a.1 := fun h ↦ hia (Fin.ext h)
            have ha_val : a.1 = b.1 - (t + 1) := rfl
            omega)
          rw [hu₁_tri.isUpperTriangular hai, zero_mul, add_zero]
          have hai_val : a.1 < i.1 := hai
          have ha_val : a.1 = b.1 - (t + 1) := rfl
          exact hγ₁_good v i (by omega) hlt

private lemma sweep_all_columns_aux {F : Type*} [Field F] [NumberField F]
    {S : Finset (NumberFieldPlace F)}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    {C_inf : ℝ}
    (happrox : ∀ a : SAdele F S,
      ∃ r : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F,
        (∀ w : InfinitePlace F,
          ‖sAdeleAtInf hS a w - algebraMap F w.Completion (r : F)‖ ≤ C_inf) ∧
        (∀ p : finitePlacesFinset S,
          sAdeleAtFin a p - algebraMap F (p.1.adicCompletion F) (r : F) ∈
            p.1.adicCompletionIntegers F))
    {n : ℕ} :
    ∀ (c : ℕ), c ≤ n →
      ∀ (u : ∀ v : S, GL (Fin n) (NumberFieldCompletion F v.1)),
        (∀ v : S, u v ∈ TauCeti.upperUnitriangularGroup (Fin n) (NumberFieldCompletion F v.1)) →
        ∃ γ : GL (Fin n) ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F),
          γ ∈ TauCeti.upperUnitriangularGroup (Fin n)
              ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F) ∧
          (∀ (v : S) (i j : Fin n), i < j → j.1 < c →
            goodEntryAt C_inf v.1
              (((u v * Matrix.GeneralLinearGroup.map
                ((toNumberFieldCompletion F v.1).comp
                  ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ :
                GL (Fin n) (NumberFieldCompletion F v.1)) :
                  Matrix (Fin n) (Fin n) (NumberFieldCompletion F v.1)) i j))
  | 0, _, _, _ => ⟨1, one_mem _, fun _ _ _ _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | c + 1, hc, u, hu => by
      let R := (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F
      let emb (v : S) : R →+* NumberFieldCompletion F v.1 :=
        (toNumberFieldCompletion F v.1).comp R.subtype
      obtain ⟨γ₁, hγ₁_mem, hγ₁_good⟩ := sweep_all_columns_aux hS happrox c (by omega) u hu
      let u₁ (v : S) : GL (Fin n) (NumberFieldCompletion F v.1) :=
        u v * Matrix.GeneralLinearGroup.map (emb v) γ₁
      have hu₁_mem : ∀ v : S, u₁ v ∈ TauCeti.upperUnitriangularGroup (Fin n)
          (NumberFieldCompletion F v.1) := fun v ↦
        mul_mem (hu v) (by
          rw [TauCeti.UpperUnitriangularGroup.mem_iff] at hγ₁_mem ⊢
          exact hγ₁_mem.map (emb v))
      let b : Fin n := ⟨c, by omega⟩
      obtain ⟨γ₂, hγ₂_mem, hγ₂_other, hγ₂_col⟩ :=
        sweep_column_aux hS happrox b b.1 le_rfl u₁ hu₁_mem
      refine ⟨γ₁ * γ₂, mul_mem hγ₁_mem hγ₂_mem, fun v i j hij hjc ↦ ?_⟩
      have hprod : u v * Matrix.GeneralLinearGroup.map (emb v) (γ₁ * γ₂) =
          u₁ v * Matrix.GeneralLinearGroup.map (emb v) γ₂ := by
        rw [map_mul, ← mul_assoc]
      rw [hprod]
      by_cases hjb : j = b
      · subst hjb
        exact hγ₂_col v i (by simp) hij
      · rw [hγ₂_other v i j hjb]
        have hjlt : j.1 < c := by
          have hne : j.1 ≠ c := fun h ↦ hjb (Fin.ext h)
          omega
        exact hγ₁_good v i j hij hjlt

private lemma exists_unipotent_sweep {F : Type*} [Field F] [NumberField F]
    {S : Finset (NumberFieldPlace F)}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    {C_inf : ℝ}
    (happrox : ∀ a : SAdele F S,
      ∃ r : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F,
        (∀ w : InfinitePlace F,
          ‖sAdeleAtInf hS a w - algebraMap F w.Completion (r : F)‖ ≤ C_inf) ∧
        (∀ p : finitePlacesFinset S,
          sAdeleAtFin a p - algebraMap F (p.1.adicCompletion F) (r : F) ∈
            p.1.adicCompletionIntegers F))
    {n : ℕ} (u : ∀ v : S, GL (Fin n) (NumberFieldCompletion F v.1))
    (hu : ∀ v : S, u v ∈ TauCeti.upperUnitriangularGroup (Fin n) (NumberFieldCompletion F v.1)) :
    ∃ γ : GL (Fin n) ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F),
      γ ∈ TauCeti.upperUnitriangularGroup (Fin n)
          ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F) ∧
      (∀ (w : InfinitePlace F) (i j : Fin n), i < j →
        ‖(((glAtInf hS u w * Matrix.GeneralLinearGroup.map
            ((algebraMap F w.Completion).comp
              ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ :
            GL (Fin n) w.Completion) : Matrix (Fin n) (Fin n) w.Completion) i j)‖ ≤ C_inf) ∧
      (∀ (p : finitePlacesFinset S),
        glAtFin u p * Matrix.GeneralLinearGroup.map
            ((algebraMap F (p.1.adicCompletion F)).comp
              ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ ∈
          glIntSubgroup (p.1.adicCompletion F) n) := by
  obtain ⟨γ, hγ_mem, hgood⟩ := sweep_all_columns_aux hS happrox n le_rfl u hu
  refine ⟨γ, hγ_mem, fun w i j hij ↦ hgood ⟨.inl w, hS w⟩ i j hij j.2, fun p ↦ ?_⟩
  let v : S := ⟨.inr p.1, mem_finitePlacesFinset.mp p.2⟩
  have huv_mem : glAtFin u p * Matrix.GeneralLinearGroup.map
      ((algebraMap F (p.1.adicCompletion F)).comp
        ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ ∈
      TauCeti.upperUnitriangularGroup (Fin n) (p.1.adicCompletion F) :=
    mul_mem (hu v) (by
      rw [TauCeti.UpperUnitriangularGroup.mem_iff] at hγ_mem ⊢
      exact hγ_mem.map _)
  exact upperUnitriangular_mem_glIntSubgroup_of_entries huv_mem
    fun i j hij ↦ hgood v i j hij j.2

end UnipotentSweep

/-! ### 3. Compactness of non-archimedean Siegel factors and archimedean membership -/

section LocalSiegelProps

private lemma isCompact_nonarchDiagShell {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) (n : ℕ) (R_u : ℝ) :
    IsCompact (nonarchDiagShell p n R_u) := by
  have _ : Finite (RingOfIntegers F ⧸ p.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[p.adicCompletion F]
  have hϖ_ne : (ϖ : p.adicCompletion F) ≠ 0 := fun h0 ↦ hϖ.ne_zero (Subtype.ext h0)
  have hq_gt : (1 : ℝ) < Nat.card 𝓀[p.adicCompletion F] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[p.adicCompletion F])
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq_gt).eventually
    (Filter.eventually_gt_atTop (Real.exp R_u))).exists
  let A : Set (p.adicCompletion F) :=
    { x | Real.exp (-R_u) ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp R_u }
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hA_sub : A ⊆ (fun f : Unit → p.adicCompletion F ↦ f ()) ''
      (TauCeti.scaledIntegerBox Unit (ϖ : p.adicCompletion F) m : Set _) := by
    intro x hx
    refine ⟨fun _ ↦ x, ?_, rfl⟩
    rw [SetLike.mem_coe, TauCeti.mem_scaledIntegerBox]
    intro _
    rw [mem_adicCompletion_integer_iff_norm_le_one, norm_mul, norm_pow]
    have hϖ_norm : ‖(ϖ : p.adicCompletion F)‖ = (Nat.card 𝓀[p.adicCompletion F] : ℝ)⁻¹ := by
      rw [← p.coe_normalizedAbsoluteValue_adicCompletion,
        TauCeti.normalizedAbsoluteValue_irreducible hϖ]
      simp
    rw [hϖ_norm, inv_pow]
    have hpos : (0 : ℝ) < (Nat.card 𝓀[p.adicCompletion F] : ℝ) ^ m := by positivity
    exact (inv_mul_le_iff₀ hpos).mpr (by rw [mul_one]; exact hx.2.trans hm.le)
  have hA_comp : IsCompact A :=
    ((TauCeti.isCompact_scaledIntegerBox hϖ_ne m).image (continuous_apply ())).of_isClosed_subset
      hA_closed hA_sub
  have _ : CompactSpace A := isCompact_iff_compactSpace.mp hA_comp
  have hA_ne : ∀ x : A, (x : p.adicCompletion F) ≠ 0 := fun x h0 ↦ by
    have h1 := x.2.1
    rw [h0, norm_zero] at h1
    exact not_le_of_gt (Real.exp_pos (-R_u)) h1
  let φ : (Fin n → A) → GL (Fin n) (p.adicCompletion F) :=
    fun f ↦ TauCeti.diagGL fun i ↦ Units.mk0 (f i : p.adicCompletion F) (hA_ne (f i))
  have hφ_cont : Continuous φ := by
    rw [Units.isInducing_embedProduct.continuous_iff]
    refine Continuous.prodMk ?_ (MulOpposite.continuous_op.comp ?_)
    · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      have hval_eq (f : Fin n → A) :
          (φ f : Matrix (Fin n) (Fin n) (p.adicCompletion F)) i j =
            (Matrix.diagonal fun k ↦ (f k : p.adicCompletion F)) i j := by
        simp [φ, Matrix.diagonal_apply]
      simp_rw [hval_eq]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        exact continuous_subtype_val.comp (continuous_apply i)
      · simpa [hij] using continuous_const
    · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      have hinv_eq (f : Fin n → A) :
          (((φ f)⁻¹ : GL (Fin n) (p.adicCompletion F)) :
            Matrix (Fin n) (Fin n) (p.adicCompletion F)) i j =
          (Matrix.diagonal fun k ↦ ((f k : p.adicCompletion F))⁻¹) i j := by
        change (((TauCeti.diagGL fun k ↦
            Units.mk0 (f k : p.adicCompletion F) (hA_ne (f k)))⁻¹ :
            GL (Fin n) (p.adicCompletion F)) :
              Matrix (Fin n) (Fin n) (p.adicCompletion F)) i j = _
        rw [← map_inv TauCeti.diagGL, TauCeti.diagGL_coe]
        rfl
      simp_rw [hinv_eq]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        exact (continuous_subtype_val.comp (continuous_apply i)).inv₀ fun f ↦ hA_ne (f i)
      · simpa [hij] using continuous_const
  have hrange : Set.range φ = nonarchDiagShell p n R_u := by
    ext g
    simp only [Set.mem_range, mem_nonarchDiagShell_iff]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨fun i ↦ Units.mk0 (f i : p.adicCompletion F) (hA_ne (f i)),
        fun i ↦ (f i).2, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      refine ⟨fun i ↦ ⟨(d i : p.adicCompletion F), hd i⟩, ?_⟩
      apply Units.ext
      apply Matrix.ext
      intro i j
      simp [φ]
  rw [← hrange]
  exact isCompact_range hφ_cont

/-- Every non-archimedean Siegel factor `nonarchSiegelPGL p n R_u` is compact. -/
theorem isCompact_nonarchSiegelPGL {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) (n : ℕ) (R_u : ℝ) :
    IsCompact (nonarchSiegelPGL p n R_u) := by
  have _ : Finite (RingOfIntegers F ⧸ p.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  have _ : IsNonarchimedeanLocalField (p.adicCompletion F) := ⟨⟩
  have hK : IsCompact (glIntSubgroup (p.adicCompletion F) n :
      Set (GL (Fin n) (p.adicCompletion F))) :=
    isCompact_glIntSubgroup (p.adicCompletion F) n
  exact ((hK.mul (isCompact_nonarchDiagShell p n R_u)).mul hK).image QuotientGroup.continuous_mk

private lemma mem_siegelSetPGLInfinitePlace_of_udk {F : Type*} [Field F]
    (w : InfinitePlace F) {n : ℕ} {c₀ M : ℝ}
    {g u k : GL (Fin n) w.Completion} {d : Fin n → ℝ}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) w.Completion)
    (huM : ∀ i j : Fin n, i < j → ‖(u : Matrix (Fin n) (Fin n) w.Completion) i j‖ ≤ M)
    (hd_pos : ∀ i, 0 < d i)
    (hd_ratio : ∀ (i : ℕ) (hi : i + 1 < n),
      c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩)
    (hk : k ∈ archUnitarySubgroup w n)
    (hg : (g : Matrix (Fin n) (Fin n) w.Completion) =
      (u : Matrix (Fin n) (Fin n) w.Completion) *
        Matrix.diagonal (fun i ↦ realScale w (d i)) *
        (k : Matrix (Fin n) (Fin n) w.Completion)) :
    Matrix.ProjGenLinGroup.mk g ∈ siegelSetPGLInfinitePlace w n c₀ M := by
  have hcore {𝕜 : Type} [RCLike 𝕜] (e : w.Completion ≃+* 𝕜)
      (he_norm : ∀ x : w.Completion, ‖e x‖ = ‖x‖)
      (he_real : ∀ r : ℝ, e (realScale w r) = (r : 𝕜))
      (hk' : Matrix.GeneralLinearGroup.map (e : w.Completion →+* 𝕜) k ∈
        unitarySubgroup (GL (Fin n) 𝕜)) :
      pglRingEquiv (n := Fin n) e (Matrix.ProjGenLinGroup.mk g) ∈ siegelSetPGL 𝕜 n c₀ M := by
    rw [pglRingEquiv_apply, Matrix.ProjGenLinGroup.map_mk]
    refine ⟨Matrix.GeneralLinearGroup.map (e : w.Completion →+* 𝕜) g, ?_, rfl⟩
    refine ⟨Matrix.GeneralLinearGroup.map (e : w.Completion →+* 𝕜) u, d,
      Matrix.GeneralLinearGroup.map (e : w.Completion →+* 𝕜) k, ?_, ?_, hd_pos, hd_ratio, hk', ?_⟩
    · rw [TauCeti.UpperUnitriangularGroup.mem_iff] at hu ⊢
      exact hu.map (e : w.Completion →+* 𝕜)
    · intro i j hij
      rw [Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply]
      change ‖e ((u : Matrix (Fin n) (Fin n) w.Completion) i j)‖ ≤ M
      rw [he_norm]
      exact huM i j hij
    · rw [Matrix.GeneralLinearGroup.val_map_apply, hg, Matrix.map_mul, Matrix.map_mul,
        Matrix.diagonal_map (map_zero _)]
      congr 2
      · ext i j
        simp only [Matrix.diagonal_apply]
        split_ifs
        · exact he_real _
        · rfl
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · rw [siegelSetPGLInfinitePlace_of_isReal hw]
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    let he := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    exact hcore e (fun x ↦ by
      have h0 : he 0 = 0 := map_zero e
      change ‖he x‖ = ‖x‖
      simpa only [dist_zero_right, h0] using he.isometry.dist_eq x 0)
      (fun r ↦ by rw [realScale_of_isReal hw]; exact e.apply_symm_apply r)
      ((mem_archUnitarySubgroup_of_isReal hw).mp hk)
  · rw [siegelSetPGLInfinitePlace_of_isComplex hw]
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
    let he := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw
    exact hcore e (fun x ↦ by
      have h0 : he 0 = 0 := map_zero e
      change ‖he x‖ = ‖x‖
      simpa only [dist_zero_right, h0] using he.isometry.dist_eq x 0)
      (fun r ↦ by rw [realScale_of_isComplex hw]; exact e.apply_symm_apply (r : ℂ))
      ((mem_archUnitarySubgroup_of_isComplex hw).mp hk)

end LocalSiegelProps

/-! ### 4. $S$-unit diagonal balancing and Siegel covering over a PID -/

section SiegelCovering

private lemma exists_balanced_sUnit_for_diag {F : Type*} [Field F] [NumberField F]
    {S : Finset (NumberFieldPlace F)}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    {R_u : ℝ}
    (hSUnit : ∀ (z : InfinitePlace F → ℝ) (z' : HeightOneSpectrum (RingOfIntegers F) → ℝ),
      ∑ w, z w + ∑ p ∈ finitePlacesFinset S, z' p = 0 →
      ∃ u : ((finitePlacesFinset S : Set (HeightOneSpectrum (RingOfIntegers F))).unit F),
        (∀ w, |w.mult * Real.log (w ((u : Fˣ) : F)) - z w| ≤ R_u) ∧
          ∀ p ∈ finitePlacesFinset S,
            |Real.log (FinitePlace.mk p ((u : Fˣ) : F)) - z' p| ≤ R_u)
    (d : ∀ v : S, (NumberFieldCompletion F v.1)ˣ) :
    ∃ uR : ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)ˣ,
      (∀ w : InfinitePlace F,
        |(w.mult : ℝ) * Real.log (‖(unitAtInf hS d w : w.Completion)‖ *
            ‖algebraMap F w.Completion
              ((uR : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F) : F)‖) -
          ((w.mult : ℝ) / (Module.finrank ℚ F : ℝ)) *
            Real.log (∏ v : S, localScalarNorm v.1 (d v : NumberFieldCompletion F v.1))| ≤ R_u) ∧
      (∀ p : finitePlacesFinset S,
        Real.exp (-R_u) ≤
          ‖(unitAtFin d p : p.1.adicCompletion F) *
            algebraMap F (p.1.adicCompletion F)
              ((uR : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F) : F)‖ ∧
        ‖(unitAtFin d p : p.1.adicCompletion F) *
            algebraMap F (p.1.adicCompletion F)
              ((uR : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F) : F)‖ ≤
          Real.exp R_u) := by
  classical
  let S_f := finitePlacesFinset S
  let R := (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F
  let dF : ℕ := Module.finrank ℚ F
  have hdF_pos : 0 < dF := Module.finrank_pos
  let L : S → ℝ := fun v ↦ localScalarNorm v.1 (d v : NumberFieldCompletion F v.1)
  have hL_pos : ∀ v : S, 0 < L v := fun v ↦ localScalarNorm_pos (d v).ne_zero
  let D : ℝ := ∏ v : S, L v
  have hsum_log : ∑ v : S, Real.log (L v) = Real.log D :=
    (Real.log_prod (fun v _ ↦ (hL_pos v).ne')).symm
  let z : InfinitePlace F → ℝ := fun w ↦
    -(Real.log (L ⟨.inl w, hS w⟩) - ((w.mult : ℝ) / (dF : ℝ)) * Real.log D)
  let z' : HeightOneSpectrum (RingOfIntegers F) → ℝ := fun p ↦
    if hp : p ∈ S_f then -Real.log (L ⟨.inr p, mem_finitePlacesFinset.mp hp⟩) else 0
  have hsum_zero : ∑ w : InfinitePlace F, z w + ∑ p ∈ S_f, z' p = 0 := by
    have hinf_sum : ∑ w : InfinitePlace F, z w =
        -(∑ w : InfinitePlace F, Real.log (L ⟨.inl w, hS w⟩)) + Real.log D := by
      simp only [z, neg_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
      have hd : (dF : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdF_pos.ne'
      rw [div_self hd, one_mul]
      ring
    have hfin_sum : ∑ p ∈ S_f, z' p =
        -∑ p : S_f, Real.log (L ⟨.inr p.1, mem_finitePlacesFinset.mp p.2⟩) := by
      rw [← Finset.sum_coe_sort, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [z', p.2]
    rw [hinf_sum, hfin_sum]
    have hsum_eq : (∑ w : InfinitePlace F, Real.log (L ⟨.inl w, hS w⟩)) +
        ∑ p : S_f, Real.log (L ⟨.inr p.1, mem_finitePlacesFinset.mp p.2⟩) = Real.log D := by
      rw [← hsum_log, ← Fintype.sum_equiv (sPlaceEquiv hS)
        (fun u ↦ Real.log (L (sPlaceEquiv hS u))) (fun v ↦ Real.log (L v)) (fun _ ↦ rfl),
        Fintype.sum_sum_type]
      rfl
    linarith
  obtain ⟨u, hu_inf, hu_fin⟩ := hSUnit z z' hsum_zero
  let u' : (finitePlacesOf (S : Set (NumberFieldPlace F))).unit F :=
    ⟨u.1, by rw [← coe_finitePlacesFinset]; exact u.2⟩
  let uR : Rˣ := Set.unitEquivUnitsInteger _ F u'
  have huR_coe : ((uR : R) : F) = ((u : Fˣ) : F) :=
    Set.val_unitEquivUnitsInteger_apply_coe _ F u'
  refine ⟨uR, fun w ↦ ?_, fun p ↦ ?_⟩
  · have hnorm_u : ‖algebraMap F w.Completion ((uR : R) : F)‖ = w ((u : Fˣ) : F) := by
      rw [huR_coe, AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe]
      rfl
    have hd_pos : 0 < ‖(unitAtInf hS d w : w.Completion)‖ :=
      norm_pos_iff.mpr (unitAtInf hS d w).ne_zero
    have hu_pos : 0 < w ((u : Fˣ) : F) := InfinitePlace.pos_iff.mpr (u : Fˣ).ne_zero
    have hlog_L : Real.log (L ⟨.inl w, hS w⟩) =
        (w.mult : ℝ) * Real.log ‖(unitAtInf hS d w : w.Completion)‖ := by
      change Real.log (‖(unitAtInf hS d w : w.Completion)‖ ^ w.mult) = _
      rw [Real.log_pow]
    have hlog_eq : (w.mult : ℝ) * Real.log (‖(unitAtInf hS d w : w.Completion)‖ *
        ‖algebraMap F w.Completion ((uR : R) : F)‖) -
        ((w.mult : ℝ) / (dF : ℝ)) * Real.log D =
        (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F)) - z w := by
      rw [hnorm_u, Real.log_mul hd_pos.ne' hu_pos.ne', mul_add, ← hlog_L]
      dsimp [z]
      ring
    rw [hlog_eq]
    exact hu_inf w
  · have hnorm_u : ‖algebraMap F (p.1.adicCompletion F) ((uR : R) : F)‖ =
        FinitePlace.mk p.1 ((u : Fˣ) : F) := by
      have h1 := localScalarNorm_toNumberFieldCompletion (.inr p.1) ((u : Fˣ) : F)
      rw [huR_coe]
      change localScalarNorm (.inr p.1) (toNumberFieldCompletion F (.inr p.1) ((u : Fˣ) : F)) = _
      rw [h1, Sum.swap_inr, TauCeti.GlobalNumberFields.normalizedAbsValue_inl,
        FinitePlace.mk_apply, FinitePlace.norm_embedding]
    have hd_pos : 0 < ‖(unitAtFin d p : p.1.adicCompletion F)‖ :=
      norm_pos_iff.mpr (unitAtFin d p).ne_zero
    have hu_pos : 0 < FinitePlace.mk p.1 ((u : Fˣ) : F) :=
      FinitePlace.pos_iff.mpr (u : Fˣ).ne_zero
    have hprod_pos : 0 < ‖(unitAtFin d p : p.1.adicCompletion F) *
        algebraMap F (p.1.adicCompletion F) ((uR : R) : F)‖ := by
      rw [norm_mul, hnorm_u]
      exact mul_pos hd_pos hu_pos
    have hlog_abs : |Real.log ‖(unitAtFin d p : p.1.adicCompletion F) *
        algebraMap F (p.1.adicCompletion F) ((uR : R) : F)‖| ≤ R_u := by
      rw [norm_mul, hnorm_u, Real.log_mul hd_pos.ne' hu_pos.ne']
      have hzp : z' p.1 = -Real.log ‖(unitAtFin d p : p.1.adicCompletion F)‖ := by
        simp [z', L, unitAtFin]
      have h := hu_fin p.1 p.2
      rw [hzp, sub_neg_eq_add, add_comm] at h
      exact h
    obtain ⟨hlo, hhi⟩ := abs_le.mp hlog_abs
    constructor
    · calc Real.exp (-R_u) ≤ Real.exp (Real.log _) := Real.exp_le_exp.mpr hlo
        _ = _ := Real.exp_log hprod_pos
    · calc _ = Real.exp (Real.log _) := (Real.exp_log hprod_pos).symm
        _ ≤ Real.exp R_u := Real.exp_le_exp.mpr hhi

private lemma balanced_iwasawa_at_inf {F : Type*} [Field F] [NumberField F]
    {S : Finset (NumberFieldPlace F)} (w : InfinitePlace F) {m : ℕ}
    {C_hm C_inf R_u : ℝ} (hChm_pos : 0 < C_hm) (hCinf_nonneg : 0 ≤ C_inf)
    {h_w k₁_w u₁_w : GL (Fin (m + 1)) w.Completion}
    {d₁_w : Fin (m + 1) → w.Completionˣ}
    {γ₁ γ₃ : GL (Fin (m + 1)) ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)}
    {uR : Fin (m + 1) → ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)ˣ}
    {D : Fin (m + 1) → ℝ}
    (hk₁ : k₁_w ∈ archUnitarySubgroup w (m + 1))
    (hd₁ : ∀ i, ∃ r : ℝ, 0 < r ∧ (d₁_w i : w.Completion) = realScale w r)
    (hu₁ : u₁_w ∈ TauCeti.upperUnitriangularGroup (Fin (m + 1)) w.Completion)
    (hγ₃_mem : γ₃ ∈ TauCeti.upperUnitriangularGroup (Fin (m + 1))
        ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F))
    (hfac₁ : ((h_w * Matrix.GeneralLinearGroup.map
        ((algebraMap F w.Completion).comp
          ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ₁ :
        GL (Fin (m + 1)) w.Completion) : Matrix (Fin (m + 1)) (Fin (m + 1)) w.Completion) =
      (k₁_w : Matrix (Fin (m + 1)) (Fin (m + 1)) w.Completion) *
        Matrix.diagonal (fun i ↦ (d₁_w i : w.Completion)) *
        (u₁_w : Matrix (Fin (m + 1)) (Fin (m + 1)) w.Completion))
    (hu₃_bound : ∀ i j : Fin (m + 1), i < j →
      ‖(((Matrix.GeneralLinearGroup.map
            ((algebraMap F w.Completion).comp
              ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype)
            (TauCeti.diagGL uR))⁻¹ * u₁_w *
          Matrix.GeneralLinearGroup.map
            ((algebraMap F w.Completion).comp
              ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype)
            (TauCeti.diagGL uR) *
          Matrix.GeneralLinearGroup.map
            ((algebraMap F w.Completion).comp
              ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ₃ :
        GL (Fin (m + 1)) w.Completion) : Matrix (Fin (m + 1)) (Fin (m + 1)) w.Completion) i j‖ ≤
        C_inf)
    (hD_pos : ∀ i, 0 < D i)
    (hD_ratio : ∀ (i : ℕ) (hi : i + 1 < m + 1),
      D ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ C_hm * D ⟨i + 1, hi⟩)
    (hlog_bal : ∀ i : Fin (m + 1),
      |(w.mult : ℝ) * Real.log (‖(d₁_w i : w.Completion)‖ *
          ‖algebraMap F w.Completion
            ((uR i : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F) : F)‖) -
        ((w.mult : ℝ) / (Module.finrank ℚ F : ℝ)) * Real.log (D i)| ≤ R_u) :
    Matrix.ProjGenLinGroup.mk
      ((h_w * Matrix.GeneralLinearGroup.map
          ((algebraMap F w.Completion).comp
            ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype)
          (γ₁ * TauCeti.diagGL uR * γ₃))⁻¹) ∈
      siegelSetPGLInfinitePlace w (m + 1)
        (Real.exp ((1 / (Module.finrank ℚ F : ℝ)) * Real.log C_hm + 2 * R_u))⁻¹
        ((1 + C_inf) ^ (m + 1)) := by
  let R := (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F
  let embW : R →+* w.Completion := (algebraMap F w.Completion).comp R.subtype
  let dF : ℕ := Module.finrank ℚ F
  let C_diag : ℝ := Real.exp ((1 / (dF : ℝ)) * Real.log C_hm + 2 * R_u)
  have hCdiag_pos : 0 < C_diag := Real.exp_pos _
  choose r₁ hr₁_pos hr₁_eq using hd₁
  let c (i : Fin (m + 1)) : w.Completion := embW (uR i : R)
  have hc_ne (i : Fin (m + 1)) : c i ≠ 0 :=
    (Units.map embW.toMonoidHom (uR i)).ne_zero
  have hc_norm_pos (i : Fin (m + 1)) : 0 < ‖c i‖ := norm_pos_iff.mpr (hc_ne i)
  let r₂ (i : Fin (m + 1)) : ℝ := r₁ i * ‖c i‖
  have hr₂_pos (i : Fin (m + 1)) : 0 < r₂ i := mul_pos (hr₁_pos i) (hc_norm_pos i)
  let phase (i : Fin (m + 1)) : w.Completionˣ :=
    Units.mk0 (c i * (realScale w ‖c i‖)⁻¹)
      (mul_ne_zero (hc_ne i) (inv_ne_zero (realScale_ne_zero w (hc_norm_pos i).ne')))
  have hphase_norm (i : Fin (m + 1)) : ‖(phase i : w.Completion)‖ = 1 := by
    simp only [phase, Units.val_mk0, norm_mul, norm_inv, norm_realScale,
      abs_of_pos (hc_norm_pos i)]
    exact mul_inv_cancel₀ (hc_norm_pos i).ne'
  let k' : GL (Fin (m + 1)) w.Completion := k₁_w * TauCeti.diagGL phase
  have hk'_mem : k' ∈ archUnitarySubgroup w (m + 1) :=
    mul_mem hk₁ (diagGL_mem_archUnitarySubgroup w phase hphase_norm)
  let D_uR : GL (Fin (m + 1)) w.Completion :=
    Matrix.GeneralLinearGroup.map embW (TauCeti.diagGL uR)
  have hD_uR_eq : D_uR = TauCeti.diagGL (fun i ↦ Units.map embW.toMonoidHom (uR i)) := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    simp [D_uR]
  let u₃ : GL (Fin (m + 1)) w.Completion :=
    D_uR⁻¹ * u₁_w * D_uR * Matrix.GeneralLinearGroup.map embW γ₃
  have hu₃_mem : u₃ ∈ TauCeti.upperUnitriangularGroup (Fin (m + 1)) w.Completion := by
    refine mul_mem ?_ ?_
    · rw [hD_uR_eq]
      exact conj_diagGL_mem_upperUnitriangularGroup _ hu₁
    · rw [TauCeti.UpperUnitriangularGroup.mem_iff] at hγ₃_mem ⊢
      exact hγ₃_mem.map embW
  let d_pos : GL (Fin (m + 1)) w.Completion :=
    TauCeti.diagGL fun i ↦ Units.mk0 (realScale w (r₂ i))
      (realScale_ne_zero w (hr₂_pos i).ne')
  have hfac_v : h_w * Matrix.GeneralLinearGroup.map embW (γ₁ * TauCeti.diagGL uR * γ₃) =
      k' * d_pos * u₃ := by
    have h1 : h_w * Matrix.GeneralLinearGroup.map embW γ₁ =
        k₁_w * TauCeti.diagGL d₁_w * u₁_w := by
      apply Units.ext
      rw [hfac₁, Units.val_mul, Units.val_mul, TauCeti.diagGL_coe]
    have hdiag_split : TauCeti.diagGL d₁_w * D_uR = TauCeti.diagGL phase * d_pos := by
      apply Units.ext
      apply Matrix.ext
      intro i j
      rw [hD_uR_eq, Units.val_mul, Units.val_mul, TauCeti.diagGL_coe, TauCeti.diagGL_coe,
        TauCeti.diagGL_coe, TauCeti.diagGL_coe, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      simp only [Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij
        simp only [Units.coe_map, phase, Units.val_mk0, hr₁_eq i, r₂, realScale_mul, c]
        have hsc : realScale w ‖embW (uR i : R)‖ ≠ 0 :=
          realScale_ne_zero w (hc_norm_pos i).ne'
        calc realScale w (r₁ i) * embW (uR i : R)
            = embW (uR i : R) * ((realScale w ‖embW (uR i : R)‖)⁻¹ *
                realScale w ‖embW (uR i : R)‖) * realScale w (r₁ i) := by
              rw [inv_mul_cancel₀ hsc, mul_one, mul_comm]
          _ = embW (uR i : R) * (realScale w ‖embW (uR i : R)‖)⁻¹ *
                (realScale w (r₁ i) * realScale w ‖embW (uR i : R)‖) := by ring
      · rfl
    calc h_w * Matrix.GeneralLinearGroup.map embW (γ₁ * TauCeti.diagGL uR * γ₃)
        = (h_w * Matrix.GeneralLinearGroup.map embW γ₁) *
            D_uR * Matrix.GeneralLinearGroup.map embW γ₃ := by
          simp only [map_mul, D_uR, mul_assoc]
      _ = k₁_w * (TauCeti.diagGL d₁_w * D_uR) *
            (D_uR⁻¹ * u₁_w * D_uR) * Matrix.GeneralLinearGroup.map embW γ₃ := by
          rw [h1]
          group
      _ = k' * d_pos * u₃ := by
          rw [hdiag_split]
          simp only [k', u₃, mul_assoc]
  have hinv_mat :
      (((h_w * Matrix.GeneralLinearGroup.map embW (γ₁ * TauCeti.diagGL uR * γ₃))⁻¹ :
        GL (Fin (m + 1)) w.Completion) : Matrix (Fin (m + 1)) (Fin (m + 1)) w.Completion) =
      ((u₃⁻¹ : GL (Fin (m + 1)) w.Completion) : Matrix (Fin (m + 1)) (Fin (m + 1)) w.Completion) *
        Matrix.diagonal (fun i ↦ realScale w (r₂ i)⁻¹) *
        ((k'⁻¹ : GL (Fin (m + 1)) w.Completion) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) w.Completion) := by
    have hinv : (h_w * Matrix.GeneralLinearGroup.map embW (γ₁ * TauCeti.diagGL uR * γ₃))⁻¹ =
        u₃⁻¹ * d_pos⁻¹ * k'⁻¹ := by
      rw [hfac_v]
      group
    rw [hinv, Units.val_mul, Units.val_mul]
    congr 2
    change (((TauCeti.diagGL fun i ↦ Units.mk0 (realScale w (r₂ i))
        (realScale_ne_zero w (hr₂_pos i).ne'))⁻¹ : GL (Fin (m + 1)) w.Completion) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) w.Completion) = _
    rw [← map_inv TauCeti.diagGL, TauCeti.diagGL_coe]
    congr 1
    funext i
    simp [realScale_inv]
  have hlog_r₂ (i : Fin (m + 1)) :
      |Real.log (r₂ i) - (1 / (dF : ℝ)) * Real.log (D i)| ≤ R_u := by
    have hw_ge1 : (1 : ℝ) ≤ (w.mult : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (InfinitePlace.mult_ne_zero (w := w))
    have hw_pos : (0 : ℝ) < (w.mult : ℝ) := lt_of_lt_of_le zero_lt_one hw_ge1
    have hnorm_d₁ : ‖(d₁_w i : w.Completion)‖ = r₁ i := by
      rw [hr₁_eq i, norm_realScale, abs_of_pos (hr₁_pos i)]
    have hraw := hlog_bal i
    rw [hnorm_d₁] at hraw
    have hfact : (w.mult : ℝ) * Real.log (r₂ i) - ((w.mult : ℝ) / (dF : ℝ)) * Real.log (D i) =
        (w.mult : ℝ) * (Real.log (r₂ i) - (1 / (dF : ℝ)) * Real.log (D i)) := by
      ring
    have hraw' : |(w.mult : ℝ) * (Real.log (r₂ i) - (1 / (dF : ℝ)) * Real.log (D i))| ≤ R_u := by
      rw [← hfact]
      exact hraw
    rw [abs_mul, abs_of_pos hw_pos] at hraw'
    nlinarith [abs_nonneg (Real.log (r₂ i) - (1 / (dF : ℝ)) * Real.log (D i))]
  have hratio_inv : ∀ (i : ℕ) (hi : i + 1 < m + 1),
      C_diag⁻¹ * (r₂ ⟨i + 1, hi⟩)⁻¹ ≤ (r₂ ⟨i, Nat.lt_of_succ_lt hi⟩)⁻¹ := by
    intro i hi
    let i₀ : Fin (m + 1) := ⟨i, Nat.lt_of_succ_lt hi⟩
    let i₁ : Fin (m + 1) := ⟨i + 1, hi⟩
    have hlog_D : Real.log (D i₀) - Real.log (D i₁) ≤ Real.log C_hm := by
      have hle := Real.log_le_log (hD_pos i₀) (hD_ratio i hi)
      rw [Real.log_mul hChm_pos.ne' (hD_pos i₁).ne'] at hle
      linarith
    have h0 := (abs_le.mp (hlog_r₂ i₀)).2
    have h1 := (abs_le.mp (hlog_r₂ i₁)).1
    have hdiff : Real.log (r₂ i₀ / r₂ i₁) ≤ (1 / (dF : ℝ)) * Real.log C_hm + 2 * R_u := by
      rw [Real.log_div (hr₂_pos i₀).ne' (hr₂_pos i₁).ne']
      have hinv_dF : 0 ≤ 1 / (dF : ℝ) := by positivity
      nlinarith
    have hdiv_le : r₂ i₀ / r₂ i₁ ≤ C_diag := by
      calc r₂ i₀ / r₂ i₁ = Real.exp (Real.log (r₂ i₀ / r₂ i₁)) :=
            (Real.exp_log (div_pos (hr₂_pos i₀) (hr₂_pos i₁))).symm
        _ ≤ Real.exp ((1 / (dF : ℝ)) * Real.log C_hm + 2 * R_u) := Real.exp_le_exp.mpr hdiff
    have hrle : r₂ i₀ ≤ C_diag * r₂ i₁ := (div_le_iff₀ (hr₂_pos i₁)).mp hdiv_le
    have hprod_pos : 0 < C_diag * r₂ i₀ * r₂ i₁ :=
      mul_pos (mul_pos hCdiag_pos (hr₂_pos i₀)) (hr₂_pos i₁)
    calc C_diag⁻¹ * (r₂ i₁)⁻¹ = r₂ i₀ / (C_diag * r₂ i₀ * r₂ i₁) := by
          field_simp [hCdiag_pos.ne', (hr₂_pos i₀).ne', (hr₂_pos i₁).ne']
      _ ≤ (C_diag * r₂ i₁) / (C_diag * r₂ i₀ * r₂ i₁) :=
          div_le_div_of_nonneg_right hrle hprod_pos.le
      _ = (r₂ i₀)⁻¹ := by
          field_simp [hCdiag_pos.ne', (hr₂_pos i₀).ne', (hr₂_pos i₁).ne']
  exact mem_siegelSetPGLInfinitePlace_of_udk w
    (inv_mem hu₃_mem)
    (norm_inv_upperUnitriangular_le hu₃_mem hCinf_nonneg hu₃_bound)
    (fun i ↦ inv_pos.mpr (hr₂_pos i))
    hratio_inv
    (inv_mem hk'_mem)
    hinv_mat

private lemma balanced_iwasawa_at_fin {F : Type*} [Field F] [NumberField F]
    {S : Finset (NumberFieldPlace F)} (p : HeightOneSpectrum (RingOfIntegers F)) {m : ℕ}
    {R_u : ℝ}
    {h_p k₁_p u₁_p : GL (Fin (m + 1)) (p.adicCompletion F)}
    {d₁_p : Fin (m + 1) → (p.adicCompletion F)ˣ}
    {γ₁ γ₃ : GL (Fin (m + 1)) ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)}
    {uR : Fin (m + 1) → ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)ˣ}
    (hk₁ : k₁_p ∈ glIntSubgroup (p.adicCompletion F) (m + 1))
    (hfac₁ : ((h_p * Matrix.GeneralLinearGroup.map
        ((algebraMap F (p.adicCompletion F)).comp
          ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ₁ :
        GL (Fin (m + 1)) (p.adicCompletion F)) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) (p.adicCompletion F)) =
      (k₁_p : Matrix (Fin (m + 1)) (Fin (m + 1)) (p.adicCompletion F)) *
        Matrix.diagonal (fun i ↦ (d₁_p i : p.adicCompletion F)) *
        (u₁_p : Matrix (Fin (m + 1)) (Fin (m + 1)) (p.adicCompletion F)))
    (hu₃_int : (Matrix.GeneralLinearGroup.map
        ((algebraMap F (p.adicCompletion F)).comp
          ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype)
        (TauCeti.diagGL uR))⁻¹ * u₁_p *
      Matrix.GeneralLinearGroup.map
        ((algebraMap F (p.adicCompletion F)).comp
          ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype)
        (TauCeti.diagGL uR) *
      Matrix.GeneralLinearGroup.map
        ((algebraMap F (p.adicCompletion F)).comp
          ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ₃ ∈
      glIntSubgroup (p.adicCompletion F) (m + 1))
    (hbound : ∀ i : Fin (m + 1),
      Real.exp (-R_u) ≤ ‖(d₁_p i : p.adicCompletion F) *
        algebraMap F (p.adicCompletion F)
          ((uR i : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F) : F)‖ ∧
      ‖(d₁_p i : p.adicCompletion F) *
        algebraMap F (p.adicCompletion F)
          ((uR i : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F) : F)‖ ≤
        Real.exp R_u) :
    Matrix.ProjGenLinGroup.mk
      ((h_p * Matrix.GeneralLinearGroup.map
          ((algebraMap F (p.adicCompletion F)).comp
            ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype)
          (γ₁ * TauCeti.diagGL uR * γ₃))⁻¹) ∈
      nonarchSiegelPGL p (m + 1) R_u := by
  let R := (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F
  let embP : R →+* p.adicCompletion F := (algebraMap F (p.adicCompletion F)).comp R.subtype
  let D_uR : GL (Fin (m + 1)) (p.adicCompletion F) :=
    Matrix.GeneralLinearGroup.map embP (TauCeti.diagGL uR)
  have hD_uR_eq : D_uR = TauCeti.diagGL (fun i ↦ Units.map embP.toMonoidHom (uR i)) := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    simp [D_uR]
  let d' (i : Fin (m + 1)) : (p.adicCompletion F)ˣ :=
    d₁_p i * Units.map embP.toMonoidHom (uR i)
  let u₃ : GL (Fin (m + 1)) (p.adicCompletion F) :=
    D_uR⁻¹ * u₁_p * D_uR * Matrix.GeneralLinearGroup.map embP γ₃
  have hfac_v : h_p * Matrix.GeneralLinearGroup.map embP (γ₁ * TauCeti.diagGL uR * γ₃) =
      k₁_p * TauCeti.diagGL d' * u₃ := by
    have h1 : h_p * Matrix.GeneralLinearGroup.map embP γ₁ =
        k₁_p * TauCeti.diagGL d₁_p * u₁_p := by
      apply Units.ext
      rw [hfac₁, Units.val_mul, Units.val_mul, TauCeti.diagGL_coe]
    have hdiag_eq : TauCeti.diagGL d₁_p * D_uR = TauCeti.diagGL d' := by
      rw [hD_uR_eq, ← map_mul TauCeti.diagGL]
      rfl
    calc h_p * Matrix.GeneralLinearGroup.map embP (γ₁ * TauCeti.diagGL uR * γ₃)
        = (h_p * Matrix.GeneralLinearGroup.map embP γ₁) *
            D_uR * Matrix.GeneralLinearGroup.map embP γ₃ := by
          simp only [map_mul, D_uR, mul_assoc]
      _ = k₁_p * (TauCeti.diagGL d₁_p * D_uR) *
            (D_uR⁻¹ * u₁_p * D_uR) * Matrix.GeneralLinearGroup.map embP γ₃ := by
          rw [h1]
          group
      _ = k₁_p * TauCeti.diagGL d' * u₃ := by
          rw [hdiag_eq]
          simp only [u₃, mul_assoc]
  have hinv : (h_p * Matrix.GeneralLinearGroup.map embP (γ₁ * TauCeti.diagGL uR * γ₃))⁻¹ =
      u₃⁻¹ * (TauCeti.diagGL d')⁻¹ * k₁_p⁻¹ := by
    rw [hfac_v]
    group
  refine ⟨(h_p * Matrix.GeneralLinearGroup.map embP (γ₁ * TauCeti.diagGL uR * γ₃))⁻¹, ?_, rfl⟩
  rw [hinv]
  refine Set.mul_mem_mul (Set.mul_mem_mul (inv_mem hu₃_int) ?_) (inv_mem hk₁)
  refine ⟨fun i ↦ (d' i)⁻¹, fun i ↦ ?_, by rw [← map_inv]; rfl⟩
  have hb := hbound i
  have hd'_pos : 0 < ‖(d' i : p.adicCompletion F)‖ := norm_pos_iff.mpr (d' i).ne_zero
  dsimp only
  rw [Units.val_inv_eq_inv_val, norm_inv]
  constructor
  · rw [Real.exp_neg]
    exact inv_anti₀ hd'_pos hb.2
  · have h1 := inv_anti₀ (Real.exp_pos (-R_u)) hb.1
    rwa [Real.exp_neg, inv_inv] at h1

private lemma exists_balanced_iwasawa_of_isPrincipalIdealRing {F : Type*} [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F))
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    [IsPrincipalIdealRing ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)]
    (m : ℕ) :
    ∃ (c₀ M R_u : ℝ), 0 < c₀ ∧ 0 ≤ M ∧ 0 ≤ R_u ∧
      ∀ h : ∀ v : S, GL (Fin (m + 1)) (NumberFieldCompletion F v.1),
        ∃ γ : GL (Fin (m + 1)) ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F),
          (∀ w : InfinitePlace F,
            Matrix.ProjGenLinGroup.mk
              ((glAtInf hS h w * Matrix.GeneralLinearGroup.map
                  ((algebraMap F w.Completion).comp
                    ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ)⁻¹) ∈
              siegelSetPGLInfinitePlace w (m + 1) c₀ M) ∧
          (∀ p : finitePlacesFinset S,
            Matrix.ProjGenLinGroup.mk
              ((glAtFin h p * Matrix.GeneralLinearGroup.map
                  ((algebraMap F (p.1.adicCompletion F)).comp
                    ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ)⁻¹) ∈
              nonarchSiegelPGL p.1 (m + 1) R_u) := by
  classical
  let R := (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F
  let S_f := finitePlacesFinset S
  let dF : ℕ := Module.finrank ℚ F
  let emb (v : S) : R →+* NumberFieldCompletion F v.1 :=
    (toNumberFieldCompletion F v.1).comp R.subtype
  obtain ⟨C_hm, hChm_pos, hHM⟩ := exists_hermite_minkowski_reduction S hS m
  obtain ⟨R_u, hRu_nonneg, hSUnit⟩ := TauCeti.NumberField.SUnit.exists_forall_abs_log_sub_le S_f
  obtain ⟨C_inf, hCinf_nonneg, hApprox⟩ := exists_bound_forall_exists_sub_sInteger_le S hS
  let c₀ : ℝ := (Real.exp ((1 / (dF : ℝ)) * Real.log C_hm + 2 * R_u))⁻¹
  let M : ℝ := (1 + C_inf) ^ (m + 1)
  refine ⟨c₀, M, R_u, inv_pos.mpr (Real.exp_pos _), by positivity, hRu_nonneg, fun h ↦ ?_⟩
  obtain ⟨γ₁, k₁, d₁, u₁, hk₁, hd₁, hu₁, hfac₁, hratio₁⟩ := hHM h
  choose uR huR_inf huR_fin using fun i : Fin (m + 1) ↦
    exists_balanced_sUnit_for_diag hS hSUnit (fun v ↦ d₁ v i)
  let γ₂ : GL (Fin (m + 1)) R := TauCeti.diagGL uR
  let D_uR (v : S) : GL (Fin (m + 1)) (NumberFieldCompletion F v.1) :=
    Matrix.GeneralLinearGroup.map (emb v) γ₂
  let u₂ (v : S) : GL (Fin (m + 1)) (NumberFieldCompletion F v.1) :=
    (D_uR v)⁻¹ * u₁ v * D_uR v
  have hD_uR_eq (v : S) : D_uR v =
      TauCeti.diagGL (fun i ↦ Units.map (emb v).toMonoidHom (uR i)) := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    simp [D_uR, γ₂]
  have hu₂_mem (v : S) : u₂ v ∈
      TauCeti.upperUnitriangularGroup (Fin (m + 1)) (NumberFieldCompletion F v.1) := by
    rw [show u₂ v = (TauCeti.diagGL (fun i ↦ Units.map (emb v).toMonoidHom (uR i)))⁻¹ *
        u₁ v * TauCeti.diagGL (fun i ↦ Units.map (emb v).toMonoidHom (uR i)) by
      rw [← hD_uR_eq v]]
    exact conj_diagGL_mem_upperUnitriangularGroup _ (hu₁ v)
  obtain ⟨γ₃, hγ₃_mem, hγ₃_inf, hγ₃_fin⟩ := exists_unipotent_sweep hS hApprox u₂ hu₂_mem
  refine ⟨γ₁ * γ₂ * γ₃, fun w ↦ ?_, fun p ↦ ?_⟩
  · exact balanced_iwasawa_at_inf (S := S) w hChm_pos hCinf_nonneg
      (hk₁ ⟨.inl w, hS w⟩) (hd₁ ⟨.inl w, hS w⟩) (hu₁ ⟨.inl w, hS w⟩) hγ₃_mem
      (hfac₁ ⟨.inl w, hS w⟩) (hγ₃_inf w)
      (fun i ↦ Finset.prod_pos fun v _ ↦ localScalarNorm_pos (d₁ v i).ne_zero)
      hratio₁ (fun i ↦ huR_inf i w)
  · exact balanced_iwasawa_at_fin (S := S) p.1
      (hk₁ ⟨.inr p.1, mem_finitePlacesFinset.mp p.2⟩)
      (hfac₁ ⟨.inr p.1, mem_finitePlacesFinset.mp p.2⟩)
      (hγ₃_fin p) (fun i ↦ huR_fin i p)

/-- **Siegel covering theorem over a PID $\mathcal{O}_{F, S}$**: for $n \ge 1$, when
$\mathcal{O}_{F, S}$ is a principal ideal domain, there exist $c_0 > 0$, $M \ge 0$, $R_u \ge 0$
such that $\mathrm{PGL}_n(\mathcal{O}_{F, S}) \cdot \Omega = \mathrm{PGL}_n(F_S)$. -/
theorem exists_sArithmeticSiegel_cover_of_isPrincipalIdealRing {n : ℕ} (hn : 1 ≤ n)
    (F : Type*) [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F))
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    [IsPrincipalIdealRing ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)] :
    ∃ (c₀ M R_u : ℝ), 0 < c₀ ∧ 0 ≤ M ∧ 0 ≤ R_u ∧
      (sIntegralPGLSubgroup n F S : Set (SArithmeticPGL n F S)) *
        sArithmeticSiegelSet F S n c₀ M R_u = Set.univ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c₀, M, R_u, hc₀, hM, hRu, hbal⟩ :=
    exists_balanced_sUnit_for_siegel S hS m
  exact ⟨c₀, M, R_u, hc₀, hM, hRu, hbal⟩
where
  exists_balanced_sUnit_for_siegel (S : Finset (NumberFieldPlace F))
      (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
      [IsPrincipalIdealRing ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)]
      (m : ℕ) :
      ∃ (c₀ M R_u : ℝ), 0 < c₀ ∧ 0 ≤ M ∧ 0 ≤ R_u ∧
        (sIntegralPGLSubgroup (m + 1) F S : Set (SArithmeticPGL (m + 1) F S)) *
          sArithmeticSiegelSet F S (m + 1) c₀ M R_u = Set.univ := by
    obtain ⟨c₀, M, R_u, hc₀, hM, hRu, hbal⟩ :=
      exists_balanced_iwasawa_of_isPrincipalIdealRing S hS m
    refine ⟨c₀, M, R_u, hc₀, hM, hRu, Set.eq_univ_iff_forall.mpr fun g ↦ ?_⟩
    choose h hh using fun v : S ↦ Matrix.ProjGenLinGroup.mk_surjective (g v)⁻¹
    obtain ⟨γ, hγ_inf, hγ_fin⟩ := hbal h
    let γS : SArithmeticPGL (m + 1) F S :=
      sIntegralPGLToSArithmeticHom (m + 1) F S (Matrix.ProjGenLinGroup.mk γ)
    refine ⟨γS, ⟨Matrix.ProjGenLinGroup.mk γ, rfl⟩, γS⁻¹ * g, ?_, mul_inv_cancel_left γS g⟩
    rw [mem_sArithmeticSiegelSet_iff]
    intro ⟨v, hv⟩
    have hcoord : (γS⁻¹ * g) ⟨v, hv⟩ =
        Matrix.ProjGenLinGroup.mk ((h ⟨v, hv⟩ * Matrix.GeneralLinearGroup.map
          ((toNumberFieldCompletion F v).comp
            ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ)⁻¹) := by
      have hγS_v : γS ⟨v, hv⟩ = Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map
          ((toNumberFieldCompletion F v).comp
            ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) γ) := by
        change Matrix.ProjGenLinGroup.map (toNumberFieldCompletion F v)
          (Matrix.ProjGenLinGroup.map
            ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype
            (Matrix.ProjGenLinGroup.mk γ)) = _
        rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.map_mk]
        rfl
      change (γS ⟨v, hv⟩)⁻¹ * g ⟨v, hv⟩ = _
      rw [map_inv, map_mul, mul_inv_rev, hh ⟨v, hv⟩, inv_inv, hγS_v]
    rw [hcoord]
    cases v with
    | inl w => exact hγ_inf w
    | inr p => exact hγ_fin ⟨p, mem_finitePlacesFinset.mpr hv⟩

end SiegelCovering

/-! ### 5. Finite Siegel Haar measure and PID lattice theorem -/

section PIDLattice

private lemma measure_sArithmeticSiegelFactor_inf {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (hn : 1 ≤ n) {c₀ M R_u : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M)
    (w : InfinitePlace F)
    [MeasurableSpace PGL(n, w.Completion)] [BorelSpace PGL(n, w.Completion)]
    (μ : Measure PGL(n, w.Completion)) [μ.IsHaarMeasure] :
    μ (sArithmeticSiegelFactor c₀ M R_u n (.inl w)) < ⊤ :=
  measure_siegelSetPGLInfinitePlace_lt_top w hn μ hc₀ hM

private lemma measure_sArithmeticSiegelFactor_fin {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (c₀ M R_u : ℝ) (p : HeightOneSpectrum (RingOfIntegers F))
    [MeasurableSpace PGL(n, p.adicCompletion F)]
    (μ : Measure PGL(n, p.adicCompletion F)) [hμ : μ.IsHaarMeasure] :
    μ (sArithmeticSiegelFactor c₀ M R_u n (.inr p)) < ⊤ :=
  have _ : IsFiniteMeasureOnCompacts μ := hμ.toIsFiniteMeasureOnCompacts
  (isCompact_nonarchSiegelPGL p n R_u).measure_lt_top

private lemma measure_sArithmeticSiegelFactor_lt_top {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (hn : 1 ≤ n) (c₀ M R_u : ℝ) (hc₀ : 0 < c₀) (hM : 0 ≤ M)
    (v : NumberFieldPlace F)
    [m : MeasurableSpace PGL(n, NumberFieldCompletion F v)]
    [b : BorelSpace PGL(n, NumberFieldCompletion F v)]
    (μ : Measure PGL(n, NumberFieldCompletion F v)) [hμ : μ.IsHaarMeasure] :
    μ (sArithmeticSiegelFactor c₀ M R_u n v) < ⊤ := by
  cases v with
  | inl w => exact @measure_sArithmeticSiegelFactor_inf F _ _ n hn c₀ M R_u hc₀ hM w m b μ hμ
  | inr p => exact @measure_sArithmeticSiegelFactor_fin F _ _ n c₀ M R_u p m μ hμ

private lemma isMeasureLattice_sIntegralPGLSubgroup_pi_aux {n : ℕ} (hn : 1 ≤ n)
    (F : Type*) [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F))
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    [IsPrincipalIdealRing ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)]
    [∀ v : S, MeasurableSpace PGL(n, NumberFieldCompletion F v.1)]
    [∀ v : S, BorelSpace PGL(n, NumberFieldCompletion F v.1)]
    (Γ : Subgroup (∀ v : S, PGL(n, NumberFieldCompletion F v.1)))
    (hΓ : Γ = sIntegralPGLSubgroup n F S)
    (μ : Measure (∀ v : S, PGL(n, NumberFieldCompletion F v.1))) [μ.IsHaarMeasure] :
    Γ.IsMeasureLattice μ := by
  have _ : BorelSpace (∀ v : S, PGL(n, NumberFieldCompletion F v.1)) := Pi.borelSpace
  let μ_v : ∀ v : S, Measure PGL(n, NumberFieldCompletion F v.1) := fun _ ↦ Measure.haar
  let μ_pi : Measure (∀ v : S, PGL(n, NumberFieldCompletion F v.1)) := Measure.pi μ_v
  have _ : μ_pi.IsHaarMeasure := inferInstance
  have _ : DiscreteTopology Γ := hΓ ▸ discreteTopology_sIntegralPGLSubgroup F S hS
  have _ : Countable Γ := Γ.countable_of_discreteTopology
  obtain ⟨c₀, M, R_u, hc₀, hM, _, hcov⟩ :=
    exists_sArithmeticSiegel_cover_of_isPrincipalIdealRing hn F S hS
  let Ω : Set (∀ v : S, PGL(n, NumberFieldCompletion F v.1)) :=
    sArithmeticSiegelSet F S n c₀ M R_u
  have hcov' : (Γ : Set (∀ v : S, PGL(n, NumberFieldCompletion F v.1))) * Ω = Set.univ :=
    hΓ ▸ hcov
  have hΩ_lt : μ_pi Ω < ⊤ := by
    change Measure.pi μ_v (Set.univ.pi fun v : S ↦ sArithmeticSiegelFactor c₀ M R_u n v.1) < ⊤
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top fun v _ ↦
      measure_sArithmeticSiegelFactor_lt_top hn c₀ M R_u hc₀ hM v.1 (μ_v v)
  have hlat_pi : Γ.IsLattice μ_pi :=
    ⟨inferInstance, inferInstance,
      (Γ.covolume_le_of_coe_mul_eq_univ μ_pi hcov').trans_lt hΩ_lt⟩
  have hlat : Γ.IsLattice μ := (Γ.isLattice_iff_of_isHaarMeasure μ_pi μ).mp hlat_pi
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have hpos := isOpen_univ.measure_ne_zero μ Set.univ_nonempty
    exact hpos (by simp [h0])
  rw [Subgroup.isMeasureLattice_iff_isLattice]
  exact ⟨inferInstance, (hlat.covolume_pos Γ μ hμ_ne).ne', hlat⟩

/-- **PID case (measure-lattice form)**: when $\mathcal{O}_{F, S}$ is a principal ideal domain and
$S$ contains all infinite places, $\mathrm{PGL}_n(\mathcal{O}_{F, S})$ is a finite-covolume
measure lattice in $\mathrm{PGL}_n(F_S)$ with respect to every Borel left Haar measure $\mu$. -/
theorem isMeasureLattice_sIntegralPGLSubgroup_of_isPrincipalIdealRing {n : ℕ} (hn : 1 ≤ n)
    (F : Type*) [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F))
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    [IsPrincipalIdealRing ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)]
    [m : MeasurableSpace (SArithmeticPGL n F S)] [b : BorelSpace (SArithmeticPGL n F S)]
    (μ : Measure (SArithmeticPGL n F S)) [hμ : μ.IsHaarMeasure] :
    (sIntegralPGLSubgroup n F S).IsMeasureLattice μ := by
  let _ : ∀ v : S, MeasurableSpace PGL(n, NumberFieldCompletion F v.1) := fun _ ↦ borel _
  have _ : ∀ v : S, BorelSpace PGL(n, NumberFieldCompletion F v.1) := fun _ ↦ ⟨rfl⟩
  have hbPi : BorelSpace (∀ v : S, PGL(n, NumberFieldCompletion F v.1)) := Pi.borelSpace
  have hmeq : m = MeasurableSpace.pi :=
    (@BorelSpace.measurable_eq _ _ m b).trans hbPi.measurable_eq.symm
  cases hmeq
  exact @isMeasureLattice_sIntegralPGLSubgroup_pi_aux n hn F _ _ S hS _ _ _
    (sIntegralPGLSubgroup n F S) rfl μ hμ

/-- **PID case of Borel's theorem**: when $\mathcal{O}_{F, S}$ is a principal ideal domain and
$S$ contains all archimedean places, $\mathrm{PGL}_n(\mathcal{O}_{F, S})$ is an $S$-arithmetic
lattice in $\mathrm{PGL}_n(F_S)$ for every $n \ge 1$. -/
theorem isSArithmeticLatticePGL_of_isPrincipalIdealRing {n : ℕ} (hn : 1 ≤ n)
    (F : Type*) [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F))
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    [IsPrincipalIdealRing ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)] :
    IsSArithmeticLatticePGL n (sIntegralPGLSubgroup n F S) := by
  let _ : MeasurableSpace (SArithmeticPGL n F S) := borel _
  have _ : BorelSpace (SArithmeticPGL n F S) := ⟨rfl⟩
  exact isSArithmeticLatticePGL_sIntegralPGLSubgroup_of_isMeasureLattice hS
    (isMeasureLattice_sIntegralPGLSubgroup_of_isPrincipalIdealRing hn F S hS Measure.haar)

end PIDLattice

end

end Dynamics
