module

public import PaperLib.NumberTheory.MultipleZeta.RacinetMilnorMoore
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Weight-Homogeneous Exponential Lifts in Racinet's $\mathsf{DM}_0$ Scheme

Assuming universal $\mathsf{DM}_0$ group closure and the graded Cartier–Milnor–Moore isomorphism
`formalMZVZeroAlgEquivGradedDualUEA`, this module constructs explicit group-like elements of
$\mathsf{DM}_0(R)$ for any commutative $\mathbb{Q}$-algebra $R$ whose leading non-trivial
homogeneous component in weight $n \ge 1$ is a prescribed $R$-linear combination of elements of
the weight-$n$ Lie subspace $\mathfrak{dm}_{0, n}$.

## Main results

* `PaperLib.MultipleZeta.exists_dmZero_weight_lift`: given a finite family of elements
  `f i ∈ lieWeight L n` ($n \ge 1$) and scalars `r i : R`, constructs `G : DoubleShuffleSeries R`
  with `IsInDMZero G`, vanishing on all words of length $1 \le |w| < n$, and equal to
  $\sum_i r_i f_i(w)$ on words of length $n$.

## References

* G. Racinet, *Doubles mélanges des polylogarithmes multiples aux racines de l'unité*,
  *Publ. Math. IHÉS* **95** (2002), 185–231, DOI: `10.1007/s102400200004`, §§3–4.
* J. W. Milnor and J. C. Moore, *On the structure of Hopf algebras*, *Ann. of Math. (2)* **81**
  (1965), 211–264, DOI: `10.2307/1970615`.
-/

public section

open MultipleZeta Finset
open scoped TensorProduct

namespace PaperLib.MultipleZeta

section WeightLift

private noncomputable def pairR (R : Type) [CommRing R] [Algebra ℚ R]
    {V : Type} [AddCommGroup V] [Module ℚ V] (ψ : V →ₗ[ℚ] ℚ) :
    (R ⊗[ℚ] V) →ₗ[ℚ] R :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun (a : R) (v : V) ↦ ψ v • a)
    (fun _ _ _ ↦ smul_add _ _ _)
    (fun _ _ _ ↦ smul_comm _ _ _)
    (fun _ _ _ ↦ by rw [map_add, add_smul])
    (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_smul]))

private lemma pairR_tmul (R : Type) [CommRing R] [Algebra ℚ R]
    {V : Type} [AddCommGroup V] [Module ℚ V] (ψ : V →ₗ[ℚ] ℚ) (a : R) (v : V) :
    pairR R ψ (a ⊗ₜ[ℚ] v) = ψ v • a :=
  rfl

private lemma pairR_mul_factor (R : Type) [CommRing R] [Algebra ℚ R]
    (L : LieSubalgebra ℚ IharaLie)
    (φ ψ : Module.Dual ℚ (UniversalEnvelopingAlgebra ℚ L))
    (z₁ z₂ : R ⊗[ℚ] UniversalEnvelopingAlgebra ℚ L) :
    pairR R (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map φ ψ)
        (Algebra.TensorProduct.map (AlgHom.id ℚ R)
            (Algebra.TensorProduct.includeLeft :
              UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ]
                UniversalEnvelopingAlgebra ℚ L ⊗[ℚ] UniversalEnvelopingAlgebra ℚ L) z₁ *
          Algebra.TensorProduct.map (AlgHom.id ℚ R)
            (Algebra.TensorProduct.includeRight :
              UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ]
                UniversalEnvelopingAlgebra ℚ L ⊗[ℚ] UniversalEnvelopingAlgebra ℚ L) z₂) =
      pairR R φ z₁ * pairR R ψ z₂ := by
  induction z₁ using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul a₁ u₁ =>
    induction z₂ using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul a₂ u₂ =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, pairR_tmul,
        LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, smul_mul_smul_comm]

private lemma pairR_liftDual_eq_zero_of_ne (R : Type) [CommRing R] [Algebra ℚ R]
    (L : LieSubalgebra ℚ IharaLie) {p k : ℕ} (hpk : k ≠ p)
    (φ : Module.Dual ℚ (ueaWeight L p))
    {z : R ⊗[ℚ] UniversalEnvelopingAlgebra ℚ L}
    (hz : z ∈ Submodule.map₂ (TensorProduct.mk ℚ R (UniversalEnvelopingAlgebra ℚ L))
      ⊤ (ueaWeight L k)) :
    pairR R (liftDual L φ) z = 0 := by
  have hle : Submodule.map₂ (TensorProduct.mk ℚ R (UniversalEnvelopingAlgebra ℚ L))
      ⊤ (ueaWeight L k) ≤ LinearMap.ker (pairR R (liftDual L φ)) := by
    rw [Submodule.map₂_le]
    intro a _ u hu
    change pairR R (liftDual L φ) (a ⊗ₜ[ℚ] u) = 0
    rw [pairR_tmul, liftDual_apply_of_mem L φ ⟨u, hu⟩, dite_eq_right hpk, zero_smul]
  exact hle hz

private lemma pairR_gmul_eq_comul (R : Type) [CommRing R] [Algebra ℚ R]
    (L : LieSubalgebra ℚ IharaLie) {p q : ℕ}
    (φ : Module.Dual ℚ (ueaWeight L p)) (ψ : Module.Dual ℚ (ueaWeight L q))
    {z : R ⊗[ℚ] UniversalEnvelopingAlgebra ℚ L}
    (hz : z ∈ Submodule.map₂ (TensorProduct.mk ℚ R (UniversalEnvelopingAlgebra ℚ L))
      ⊤ (ueaWeight L (p + q))) :
    pairR R (liftDual L (GradedDualUEA.gmul L φ ψ)) z =
      pairR R (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (liftDual L φ) (liftDual L ψ))
        (Algebra.TensorProduct.map (AlgHom.id ℚ R) (ueaComul L) z) := by
  have hle : Submodule.map₂ (TensorProduct.mk ℚ R (UniversalEnvelopingAlgebra ℚ L))
      ⊤ (ueaWeight L (p + q)) ≤
      LinearMap.eqLocus
        (pairR R (liftDual L (GradedDualUEA.gmul L φ ψ)))
        ((pairR R (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (liftDual L φ) (liftDual L ψ))).comp
          (Algebra.TensorProduct.map (AlgHom.id ℚ R) (ueaComul L)).toLinearMap) := by
    rw [Submodule.map₂_le]
    intro a _ u hu
    change pairR R (liftDual L (GradedDualUEA.gmul L φ ψ)) (a ⊗ₜ[ℚ] u) =
      pairR R (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (liftDual L φ) (liftDual L ψ))
        (Algebra.TensorProduct.map (AlgHom.id ℚ R) (ueaComul L) (a ⊗ₜ[ℚ] u))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, pairR_tmul, pairR_tmul,
      liftDual_apply_of_mem L _ ⟨u, hu⟩, dite_eq_left rfl]
    congr 1
  exact hle hz

private lemma pow_mem_tensorWeight (R : Type) [CommRing R] [Algebra ℚ R]
    (L : LieSubalgebra ℚ IharaLie) {n : ℕ}
    {x : R ⊗[ℚ] UniversalEnvelopingAlgebra ℚ L}
    (hx : x ∈ Submodule.map₂ (TensorProduct.mk ℚ R (UniversalEnvelopingAlgebra ℚ L))
      ⊤ (ueaWeight L n)) :
    ∀ k : ℕ, x ^ k ∈ Submodule.map₂ (TensorProduct.mk ℚ R (UniversalEnvelopingAlgebra ℚ L))
      ⊤ (ueaWeight L (k * n)) := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    change (1 : R) ⊗ₜ[ℚ] (1 : UniversalEnvelopingAlgebra ℚ L) ∈ _
    exact Submodule.apply_mem_map₂ (TensorProduct.mk ℚ R _) Submodule.mem_top
      (one_mem_ueaWeight_zero L)
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    have hmul_mem : ∀ {p q : ℕ} {z₁ z₂ : R ⊗[ℚ] UniversalEnvelopingAlgebra ℚ L},
        z₁ ∈ Submodule.map₂ (TensorProduct.mk ℚ R _) ⊤ (ueaWeight L p) →
        z₂ ∈ Submodule.map₂ (TensorProduct.mk ℚ R _) ⊤ (ueaWeight L q) →
        z₁ * z₂ ∈ Submodule.map₂ (TensorProduct.mk ℚ R _) ⊤ (ueaWeight L (p + q)) := by
      intro p q z₁ z₂ hz₁ hz₂
      have h1 : Submodule.map₂ (TensorProduct.mk ℚ R _) ⊤ (ueaWeight L p) ≤
          (Submodule.map₂ (TensorProduct.mk ℚ R _) ⊤ (ueaWeight L (p + q))).comap
            (LinearMap.mulRight ℚ z₂) := by
        rw [Submodule.map₂_le]
        intro a₁ _ u₁ hu₁
        have h2 : Submodule.map₂ (TensorProduct.mk ℚ R _) ⊤ (ueaWeight L q) ≤
            (Submodule.map₂ (TensorProduct.mk ℚ R _) ⊤ (ueaWeight L (p + q))).comap
              (LinearMap.mulLeft ℚ (a₁ ⊗ₜ[ℚ] u₁)) := by
          rw [Submodule.map₂_le]
          intro a₂ _ u₂ hu₂
          change (a₁ ⊗ₜ[ℚ] u₁) * (a₂ ⊗ₜ[ℚ] u₂) ∈
            Submodule.map₂ (TensorProduct.mk ℚ R _) ⊤ (ueaWeight L (p + q))
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          exact Submodule.apply_mem_map₂ (TensorProduct.mk ℚ R _) Submodule.mem_top
            (mul_mem_ueaWeight L hu₁ hu₂)
        exact h2 hz₂
      exact h1 hz₁
    exact hmul_mem ih hx

/-- **Weight-homogeneous exponential lift in $\mathsf{DM}_0(R)$**: assuming universal
$\mathsf{DM}_0$ group closure `hmul`, any $R$-linear combination of weight-$n$ elements of
`L` ($n \ge 1$, `L.toSubmodule = dm0Submodule`) lifts to a group-like element `G` of
$\mathsf{DM}_0(R)$ vanishing in weights $1 \le |w| < n$ and agreeing with that combination in
weight $n$. -/
theorem exists_dmZero_weight_lift
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule)
    (R : Type) [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n)
    {ι : Type} [Fintype ι] (f : ι → lieWeight L n) (r : ι → R) :
    ∃ G : DoubleShuffleSeries R, IsInDMZero G ∧
      (∀ w : List HoffmanLetter, 1 ≤ w.length → w.length < n → G.coeff w = 0) ∧
      (∀ w : List HoffmanLetter, w.length = n →
        G.coeff w = ∑ i, r i * algebraMap ℚ R (((f i : L) : IharaLie).val.coeff w)) := by
  let U := UniversalEnvelopingAlgebra ℚ L
  let x : R ⊗[ℚ] U := ∑ i, r i ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ (f i : L)
  have hx_wt : x ∈ Submodule.map₂ (TensorProduct.mk ℚ R U) ⊤ (ueaWeight L n) :=
    Submodule.sum_mem _ fun i _ ↦
      Submodule.apply_mem_map₂ (TensorProduct.mk ℚ R U) Submodule.mem_top (ι_mem_ueaWeight L (f i))
  let ι₁ : (R ⊗[ℚ] U) →ₐ[ℚ] (R ⊗[ℚ] (U ⊗[ℚ] U)) :=
    Algebra.TensorProduct.map (AlgHom.id ℚ R) Algebra.TensorProduct.includeLeft
  let ι₂ : (R ⊗[ℚ] U) →ₐ[ℚ] (R ⊗[ℚ] (U ⊗[ℚ] U)) :=
    Algebra.TensorProduct.map (AlgHom.id ℚ R) Algebra.TensorProduct.includeRight
  let ΔR : (R ⊗[ℚ] U) →ₐ[ℚ] (R ⊗[ℚ] (U ⊗[ℚ] U)) :=
    Algebra.TensorProduct.map (AlgHom.id ℚ R) (ueaComul L)
  have hΔx : ΔR x = ι₁ x + ι₂ x := by
    simp only [x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ΔR, ι₁, ι₂, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
    rw [ueaComul_ι L (f i : L), TensorProduct.tmul_add]
  have hcomm : Commute (ι₁ x) (ι₂ x) := by
    change ι₁ x * ι₂ x = ι₂ x * ι₁ x
    simp only [x, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ι₁, ι₂, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_comm (r i) (r j)]
  let αPiece (m : ℕ) : Module.Dual ℚ (ueaWeight L m) →ₗ[ℚ] R :=
    if n ∣ m then
      { toFun := fun φ ↦ (((m / n).factorial : ℚ)⁻¹) • pairR R (liftDual L φ) (x ^ (m / n))
        map_add' := fun φ₁ φ₂ ↦ by
          have hadd : pairR R (liftDual L (φ₁ + φ₂)) (x ^ (m / n)) =
              pairR R (liftDual L φ₁) (x ^ (m / n)) + pairR R (liftDual L φ₂) (x ^ (m / n)) := by
            induction (x ^ (m / n)) using TensorProduct.inductionOn with
            | add a b ha hb => simp only [map_add, ha, hb]; abel
            | tmul a u => simp only [pairR_tmul, liftDual_add, LinearMap.add_apply, add_smul]
          rw [hadd, smul_add]
        map_smul' := fun c φ ↦ by
          have hsm : pairR R (liftDual L (c • φ)) (x ^ (m / n)) =
              c • pairR R (liftDual L φ) (x ^ (m / n)) := by
            induction (x ^ (m / n)) using TensorProduct.inductionOn with
            | add a b ha hb => simp only [map_add, ha, hb, smul_add]
            | tmul a u =>
              simp only [pairR_tmul, liftDual_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul]
          rw [hsm, smul_comm]; rfl }
    else 0
  let αLin : GradedDualUEA L →ₗ[ℚ] R := DirectSum.toModule ℚ ℕ R αPiece
  have hα_of : ∀ (m : ℕ) (φ : Module.Dual ℚ (ueaWeight L m)),
      αLin (DirectSum.of (fun k ↦ Module.Dual ℚ (ueaWeight L k)) m φ) = αPiece m φ :=
    fun m φ ↦ by
      change DirectSum.toModule ℚ ℕ R αPiece
        (DirectSum.lof ℚ ℕ (fun k ↦ Module.Dual ℚ (ueaWeight L k)) m φ) = αPiece m φ
      exact DirectSum.toModule_lof (R := ℚ) (M := fun k ↦ Module.Dual ℚ (ueaWeight L k)) m φ
  have hα_one : αLin 1 = 1 := by
    change αLin (DirectSum.of (fun k ↦ Module.Dual ℚ (ueaWeight L k)) 0 (GradedDualUEA.gone L)) = 1
    rw [hα_of]
    simp only [αPiece, dvd_zero, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, Nat.zero_div,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero]
    change pairR R (liftDual L (GradedDualUEA.gone L)) ((1 : R) ⊗ₜ[ℚ] (1 : U)) = 1
    rw [pairR_tmul, liftDual_apply_of_mem L _ ⟨1, one_mem_ueaWeight_zero L⟩, dite_eq_left rfl]
    change Coalgebra.counit (R := ℚ) (1 : U) • (1 : R) = 1
    rw [Bialgebra.counit_one, one_smul]
  have hα_mul_of : ∀ (p q : ℕ) (φ : Module.Dual ℚ (ueaWeight L p))
      (ψ : Module.Dual ℚ (ueaWeight L q)),
      αLin (DirectSum.of (fun k ↦ Module.Dual ℚ (ueaWeight L k)) p φ *
          DirectSum.of (fun k ↦ Module.Dual ℚ (ueaWeight L k)) q ψ) =
        αLin (DirectSum.of (fun k ↦ Module.Dual ℚ (ueaWeight L k)) p φ) *
          αLin (DirectSum.of (fun k ↦ Module.Dual ℚ (ueaWeight L k)) q ψ) := by
    intro p q φ ψ
    rw [DirectSum.of_mul_of, hα_of, hα_of, hα_of]
    by_cases hpq : n ∣ p + q
    · have hd_eq : (p + q) / n * n = p + q := Nat.div_mul_cancel hpq
      set d := (p + q) / n
      have hxd_mem : x ^ d ∈ Submodule.map₂ (TensorProduct.mk ℚ R U) ⊤ (ueaWeight L (p + q)) := by
        rw [← hd_eq]; exact pow_mem_tensorWeight R L hx_wt d
      have hΔpow : ΔR (x ^ d) =
          ∑ k ∈ Finset.range (d + 1), (d.choose k : ℕ) • (ι₁ (x ^ k) * ι₂ (x ^ (d - k))) := by
        rw [map_pow, hΔx, hcomm.add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← map_pow, ← map_pow, nsmul_eq_mul']
      have hlhs : pairR R (liftDual L (GradedDualUEA.gmul L φ ψ)) (x ^ d) =
          ∑ k ∈ Finset.range (d + 1), (d.choose k : ℕ) •
            (pairR R (liftDual L φ) (x ^ k) * pairR R (liftDual L ψ) (x ^ (d - k))) := by
        rw [pairR_gmul_eq_comul R L φ ψ hxd_mem, hΔpow, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_nsmul, pairR_mul_factor]
      by_cases hp : n ∣ p
      · have hq : n ∣ q := (Nat.dvd_add_right hp).mp hpq
        have hp_eq : p / n * n = p := Nat.div_mul_cancel hp
        have hq_eq : q / n * n = q := Nat.div_mul_cancel hq
        have hk0_le : p / n ≤ d := by
          have : p / n * n ≤ d * n := by omega
          exact Nat.le_of_mul_le_mul_right this (by omega)
        have hsub_eq : d - p / n = q / n := by
          have h1 : (d - p / n) * n = q / n * n := by
            rw [Nat.sub_mul, hd_eq, hp_eq, hq_eq]; omega
          exact Nat.eq_of_mul_eq_mul_right (by omega) h1
        have hsum_single : ∑ k ∈ Finset.range (d + 1), (d.choose k : ℕ) •
            (pairR R (liftDual L φ) (x ^ k) * pairR R (liftDual L ψ) (x ^ (d - k))) =
            (d.choose (p / n) : ℕ) •
              (pairR R (liftDual L φ) (x ^ (p / n)) * pairR R (liftDual L ψ) (x ^ (q / n))) := by
          rw [Finset.sum_eq_single (p / n)]
          · rw [hsub_eq]
          · intro k _ hkne
            have hkn_ne : k * n ≠ p := by
              intro heq
              exact hkne (Nat.eq_of_mul_eq_mul_right (by omega) (heq.trans hp_eq.symm))
            rw [pairR_liftDual_eq_zero_of_ne R L hkn_ne φ (pow_mem_tensorWeight R L hx_wt k),
              zero_mul, smul_zero]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk0_le)) hnot
        simp only [αPiece, hpq, hp, hq, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
        change ((d.factorial : ℚ)⁻¹) • pairR R (liftDual L (GradedDualUEA.gmul L φ ψ)) (x ^ d) = _
        rw [hlhs, hsum_single, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm]
        congr 1
        have hfact : (d.choose (p / n) : ℚ) * ((p / n).factorial : ℚ) * ((q / n).factorial : ℚ) =
            (d.factorial : ℚ) := by
          have hnat := Nat.choose_mul_factorial_mul_factorial hk0_le
          rw [hsub_eq] at hnat
          exact_mod_cast hnat
        have hfp : ((p / n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfq : ((q / n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfd : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hfp, hfq, hfd]
        linarith
      · simp only [αPiece, hpq, hp, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply, zero_mul]
        change ((d.factorial : ℚ)⁻¹) • pairR R (liftDual L (GradedDualUEA.gmul L φ ψ)) (x ^ d) = 0
        rw [hlhs]
        have hzero : ∑ k ∈ Finset.range (d + 1), (d.choose k : ℕ) •
            (pairR R (liftDual L φ) (x ^ k) * pairR R (liftDual L ψ) (x ^ (d - k))) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hkn_ne : k * n ≠ p := fun heq ↦ hp ⟨k, by rw [mul_comm, heq]⟩
          rw [pairR_liftDual_eq_zero_of_ne R L hkn_ne φ (pow_mem_tensorWeight R L hx_wt k),
            zero_mul, smul_zero]
        rw [hzero, smul_zero]
    · simp only [αPiece, hpq, ↓reduceIte, LinearMap.zero_apply]
      by_cases hp : n ∣ p
      · have hq : ¬ n ∣ q := fun hq ↦ hpq (dvd_add hp hq)
        simp [hq]
      · simp [hp]
  let α : GradedDualUEA L →ₐ[ℚ] R :=
    AlgHom.ofLinearMap αLin hα_one (fun a b ↦ by
      induction a using DirectSum.induction_on with
      | zero => simp
      | add a₁ a₂ h1 h2 => simp only [add_mul, map_add, h1, h2]
      | of p φ =>
        induction b using DirectSum.induction_on with
        | zero => simp
        | add b₁ b₂ h1 h2 => simp only [mul_add, map_add, h1, h2]
        | of q ψ => exact hα_mul_of p q φ ψ)
  let β : FormalMZVZeroAlgebra →ₐ[ℚ] R :=
    α.comp (formalMZVZeroAlgEquivGradedDualUEA hmul L hL).toAlgHom
  let G : DoubleShuffleSeries R := ((dmZeroEquivAlgHom R).symm β).1
  refine ⟨G, ((dmZeroEquivAlgHom R).symm β).2, ?_, ?_⟩
  · intro w hw1 hwn
    have hcoeff : G.coeff w =
        β (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) := by
      dsimp only [G]
      rw [dmZeroEquivAlgHom_symm_apply_coe, WordPowerSeries.coeff_mapAlgHom,
        coeff_univFormalMZVZeroSeries]
    rcases formalMZVZeroAlgEquivGradedDualUEA_apply_word_weight hmul L hL w with ⟨φ, hφ_eq, _⟩
    rw [hcoeff]
    change α (formalMZVZeroAlgEquivGradedDualUEA hmul L hL
      (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)))) = 0
    rw [hφ_eq]
    change αLin (DirectSum.of (fun k ↦ Module.Dual ℚ (ueaWeight L k)) w.length φ) = 0
    rw [hα_of]
    have hndvd : ¬ n ∣ w.length := fun h ↦ by
      have := Nat.le_of_dvd (by omega) h
      omega
    simp [αPiece, hndvd]
  · intro w hw
    have hcoeff : G.coeff w =
        β (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) := by
      dsimp only [G]
      rw [dmZeroEquivAlgHom_symm_apply_coe, WordPowerSeries.coeff_mapAlgHom,
        coeff_univFormalMZVZeroSeries]
    rcases formalMZVZeroAlgEquivGradedDualUEA_apply_word_weight hmul L hL w with ⟨φ, hφ_eq, hφ_ι⟩
    rw [hcoeff]
    change α (formalMZVZeroAlgEquivGradedDualUEA hmul L hL
      (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)))) = _
    rw [hφ_eq]
    change αLin (DirectSum.of (fun k ↦ Module.Dual ℚ (ueaWeight L k)) w.length φ) = _
    rw [hα_of]
    have hdvd : n ∣ w.length := hw ▸ dvd_refl n
    have hdiv : w.length / n = 1 := by rw [hw, Nat.div_self (by omega)]
    simp only [αPiece, hdvd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, hdiv,
      Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one, x, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pairR_tmul, liftDual_apply_of_mem L φ
      ⟨UniversalEnvelopingAlgebra.ι ℚ (f i : L), ι_mem_ueaWeight L (f i)⟩,
      dite_eq_left hw.symm]
    have hval : φ ⟨UniversalEnvelopingAlgebra.ι ℚ (f i : L),
        hw ▸ ι_mem_ueaWeight L (f i)⟩ = ((f i : L) : IharaLie).val.coeff w := by
      subst hw
      exact hφ_ι (f i)
    rw [hval, Algebra.smul_def, mul_comm]

end WeightLift

end PaperLib.MultipleZeta
