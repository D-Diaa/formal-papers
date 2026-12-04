module

public import PaperLib.Algebra.HopfAlgebra.FominKirillov.Embedding

/-!
# Fomin–Kirillov Algebras: Fomin–Procesi Inductive Differential Lift

Under standard Lean axioms, development of the general braided Leibniz rule for `fkLeftDiff`, the
canonical retraction
`projPred`, homogeneity of `fpSubalgebra` under `degProj` and `weightProj`, the low-rank vanishing
`degSpace_eq_bot_of_le_two`, and the Fomin–Procesi inductive lift `ker_comulDegComp_one_succ`
showing that injectivity of $\Delta_{1, k-1}$ on $\mathcal{C}_m(K)_k$ and $\mathcal{E}_m(K)_k$ for
$2 \le k \le d$ implies injectivity of $\Delta_{1, d-1}$ on all of $\mathcal{E}_{m+1}(K)_d$.

## Main declarations

- **General braided Leibniz rule**: `PaperLib.FominKirillov.fkLeftDiff_mul_of_mem_weightSpace`.
- **Successor embedding and retraction**: `PaperLib.FominKirillov.embedSucc_eq_embedOfInjective`,
  `PaperLib.FominKirillov.embedSucc_mem_degSpace`, `PaperLib.FominKirillov.fkLeftDiff_embedSucc`,
  `PaperLib.FominKirillov.projPred`, `PaperLib.FominKirillov.projPred_def`,
  `PaperLib.FominKirillov.projPred_starGen`,
  `PaperLib.FominKirillov.projPred_gen_castSucc`, `PaperLib.FominKirillov.projPred_embedSucc`,
  `PaperLib.FominKirillov.projPred_cToFK_eq_counit`,
  `PaperLib.FominKirillov.degProj_mem_fpSubalgebra`.
- **Low-rank base case and Fomin–Procesi inductive lift**:
  `PaperLib.FominKirillov.degSpace_eq_bot_of_le_two`,
  `PaperLib.FominKirillov.ker_comulDegComp_one_of_le_two`,
  `PaperLib.FominKirillov.ker_comulDegComp_one_succ`.
-/

public section

open scoped TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace)
open NicholsAlgebra (BraidedTensor)

namespace PaperLib

namespace FominKirillov

section FPInductiveDiff

/-! ### 1. Ring-Level Leibniz Rule, Retraction, and Fomin–Procesi Bidegree Projections -/

section RingLevel

variable {K : Type*} [CommRing K]

/-- General braided Leibniz rule for `fkLeftDiff`:
`D_L(a * b) = (id ⊗ (· * b))(D_L(a)) + ((g • ·) ⊗ (a * ·))(D_L(b))` for `a ∈ weightSpace g`. -/
theorem fkLeftDiff_mul_of_mem_weightSpace {n : ℕ} {g : Equiv.Perm (Fin n)}
    {a : FominKirillovAlgebra K n}
    (ha : a ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g)
    (b : FominKirillovAlgebra K n) :
    fkLeftDiff K n (a * b) =
      TensorProduct.map LinearMap.id (LinearMap.mulRight K b) (fkLeftDiff K n a) +
      TensorProduct.map
        (NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K) g).toLinearMap
        (LinearMap.mulLeft K a) (fkLeftDiff K n b) := by
  let A := FominKirillovAlgebra K n
  let G := Equiv.Perm (Fin n)
  have hdeg1_mul : ∀ x y : A,
      degProj K n 1 (x * y) =
        counit K n y • degProj K n 1 x + counit K n x • degProj K n 1 y := fun x y ↦ by
    obtain ⟨N₁, hx⟩ := exists_finset_sum_degProj x
    obtain ⟨N₂, hy⟩ := exists_finset_sum_degProj y
    have hsum : degProj K n 1 (x * y) =
        ∑ d₁ ∈ Finset.range (N₁ + 1), ∑ d₂ ∈ Finset.range (N₂ + 1),
          degProj K n 1 (degProj K n d₁ x * degProj K n d₂ y) := by
      conv_lhs => rw [hx, hy]
      simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
    have h01 : degProj K n 1 (degProj K n 0 x * degProj K n 1 y) =
        counit K n x • degProj K n 1 y := by
      rw [degProj_zero_eq_counit, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
        degProj_of_mem (degProj_mem_degSpace 1 y)]
    have h10 : degProj K n 1 (degProj K n 1 x * degProj K n 0 y) =
        counit K n y • degProj K n 1 x := by
      rw [degProj_zero_eq_counit, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul,
        degProj_of_mem (degProj_mem_degSpace 1 x)]
    by_cases hN₁ : N₁ = 0
    · subst hN₁
      have hx1 : degProj K n 1 x = 0 := by
        conv_lhs => rw [hx, Finset.range_one, Finset.sum_singleton]
        exact degProj_of_mem_of_ne one_ne_zero (degProj_mem_degSpace 0 x)
      rw [hx1, smul_zero, zero_add, hsum, Finset.range_one, Finset.sum_singleton]
      by_cases hN₂ : N₂ = 0
      · subst hN₂
        have hy1 : degProj K n 1 y = 0 := by
          conv_lhs => rw [hy, Finset.range_one, Finset.sum_singleton]
          exact degProj_of_mem_of_ne one_ne_zero (degProj_mem_degSpace 0 y)
        rw [hy1, smul_zero, Finset.range_one, Finset.sum_singleton,
          degProj_of_mem_of_ne one_ne_zero
            (mul_mem_degSpace (degProj_mem_degSpace 0 x) (degProj_mem_degSpace 0 y))]
      · rw [Finset.sum_eq_single 1
          (fun d₂ _ hd₂ ↦ degProj_of_mem_of_ne (by omega)
            (mul_mem_degSpace (degProj_mem_degSpace 0 x) (degProj_mem_degSpace d₂ y)))
          (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h), h01]
    · by_cases hN₂ : N₂ = 0
      · subst hN₂
        have hy1 : degProj K n 1 y = 0 := by
          conv_lhs => rw [hy, Finset.range_one, Finset.sum_singleton]
          exact degProj_of_mem_of_ne one_ne_zero (degProj_mem_degSpace 0 y)
        rw [hy1, smul_zero, add_zero, hsum, Finset.sum_eq_single 1
          (fun d₁ _ hd₁ ↦ by
            rw [Finset.range_one, Finset.sum_singleton]
            exact degProj_of_mem_of_ne (by omega)
              (mul_mem_degSpace (degProj_mem_degSpace d₁ x) (degProj_mem_degSpace 0 y)))
          (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
          Finset.range_one, Finset.sum_singleton, h10]
      · rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ N₁)),
          Finset.sum_eq_single 1
          (fun d₁ hd₁ hd1 ↦ Finset.sum_eq_zero fun d₂ _ ↦ degProj_of_mem_of_ne
            (by have := (Finset.mem_erase.mp hd₁).1; omega)
            (mul_mem_degSpace (degProj_mem_degSpace d₁ x) (degProj_mem_degSpace d₂ y)))
          (fun h ↦ absurd (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr (by omega)⟩) h),
          Finset.sum_eq_single 1
          (fun d₂ _ hd₂ ↦ degProj_of_mem_of_ne (by omega)
            (mul_mem_degSpace (degProj_mem_degSpace 0 x) (degProj_mem_degSpace d₂ y)))
          (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
          Finset.sum_eq_single 0
          (fun d₂ _ hd₂ ↦ degProj_of_mem_of_ne (by omega)
            (mul_mem_degSpace (degProj_mem_degSpace 1 x) (degProj_mem_degSpace d₂ y)))
          (fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N₂)) h),
          h01, h10, add_comm]
  have hact_deg : ∀ (σ : G) (u : A),
      degProj K n 1 (MonoidAlgebra.single σ (1 : K) • u) =
        MonoidAlgebra.single σ (1 : K) • degProj K n 1 u := fun σ u ↦
    degProj_comm_of_preserves (NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K) σ).toLinearMap
      (fun _ _ h ↦ single_one_smul_mem_degSpace σ h) 1 u
  have hstep : ∀ (z w : BraidedTensor K G A A),
      TensorProduct.map (degProj K n 1) LinearMap.id
        (weightProj K G (BraidedTensor K G A A) g z * w).toTensor =
        TensorProduct.map LinearMap.id
          (LinearMap.mulRight K (BraidedTensor.counitLeft (counit K n)
            (counit_single_one_smul (K := K) (n := n)) w))
          (TensorProduct.map (degProj K n 1) LinearMap.id
            (weightProj K G (BraidedTensor K G A A) g z).toTensor) +
        TensorProduct.map
          (NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K) g).toLinearMap
          (LinearMap.mulLeft K (BraidedTensor.counitLeft (counit K n)
            (counit_single_one_smul (K := K) (n := n))
              (weightProj K G (BraidedTensor K G A A) g z)))
          (TensorProduct.map (degProj K n 1) LinearMap.id w.toTensor) := by
    intro z w
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ =>
      have hmL : ∀ (x₁ x₂ : A) (t : A ⊗[K] A),
          TensorProduct.map (NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K) g).toLinearMap
            (LinearMap.mulLeft K (x₁ + x₂)) t =
          TensorProduct.map (NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K) g).toLinearMap
            (LinearMap.mulLeft K x₁) t +
          TensorProduct.map (NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K) g).toLinearMap
            (LinearMap.mulLeft K x₂) t := fun x₁ x₂ t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul u v => simp [add_mul, TensorProduct.tmul_add]
        | add _ _ ih1 ih2 => simp only [map_add, ih1, ih2]; abel
      rw [map_add, add_mul, BraidedTensor.toTensor_add, map_add, BraidedTensor.toTensor_add,
        map_add, map_add, map_add, hmL, h₁, h₂]
      abel
    | btmul_case u₁ v₁ =>
      induction w using BraidedTensor.inductionOn with
      | add_case w₁ w₂ ih₁ ih₂ =>
        have hmR : ∀ (y₁ y₂ : A) (t : A ⊗[K] A),
            TensorProduct.map (LinearMap.id (R := K) (M := A)) (LinearMap.mulRight K (y₁ + y₂)) t =
            TensorProduct.map LinearMap.id (LinearMap.mulRight K y₁) t +
            TensorProduct.map LinearMap.id (LinearMap.mulRight K y₂) t := fun y₁ y₂ t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul u v => simp [mul_add, TensorProduct.tmul_add]
          | add _ _ j₁ j₂ => simp only [map_add, j₁, j₂]; abel
        simp only [mul_add, BraidedTensor.toTensor_add, map_add, hmR, ih₁, ih₂]
        abel
      | btmul_case u₂ v₂ =>
        rw [← weightDecomposition_sum (R := K) (G := G) u₁,
          ← weightDecomposition_sum (R := K) (G := G) v₁, Finsupp.sum, Finsupp.sum,
          BraidedTensor.sum_btmul_sum, map_sum, Finset.sum_mul, BraidedTensor.toTensor_sum,
          map_sum, BraidedTensor.toTensor_sum, map_sum, map_sum, map_sum]
        have hmL_sum : ∀ (s : Finset G) (F : G → A) (t : A ⊗[K] A),
            TensorProduct.map (NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K) g).toLinearMap
              (LinearMap.mulLeft K (∑ h ∈ s, F h)) t =
            ∑ h ∈ s, TensorProduct.map
              (NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K) g).toLinearMap
              (LinearMap.mulLeft K (F h)) t := fun s F t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul u v => simp [Finset.sum_mul, TensorProduct.tmul_sum]
          | add _ _ j₁ j₂ => simp only [map_add, Finset.sum_add_distrib, j₁, j₂]
        rw [hmL_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
        rw [map_sum, Finset.sum_mul, BraidedTensor.toTensor_sum, map_sum,
          BraidedTensor.toTensor_sum, map_sum, map_sum, map_sum, hmL_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
        rw [weightDecomposition_apply, weightDecomposition_apply]
        set u₁' := weightProj K G A g₁ u₁
        set v₁' := weightProj K G A g₂ v₁
        have hu₁' : u₁' ∈ weightSpace K G A g₁ := weightProj_mem_weightSpace g₁ u₁
        have hv₁' : v₁' ∈ weightSpace K G A g₂ := weightProj_mem_weightSpace g₂ v₁
        have hbt := BraidedTensor.btmul_mem_weightSpace hu₁' hv₁'
        by_cases hgg : g = g₁ * g₂
        · subst hgg
          rw [TauCeti.Comodule.weightProj_of_mem hbt,
            BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hv₁',
            BraidedTensor.toTensor_btmul, BraidedTensor.toTensor_btmul,
            BraidedTensor.toTensor_btmul]
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mulRight_apply,
            LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
            NicholsAlgebra.IsYDAlgebra.actAlgHom_apply, BraidedTensor.counitLeft_btmul,
            hdeg1_mul, hact_deg, TensorProduct.add_tmul, TensorProduct.smul_tmul]
          rw [counit_single_one_smul]
          by_cases hg₁ : g₁ = 1
          · subst hg₁
            rw [one_mul, ← mul_smul_comm, smul_mul_assoc]
          · rw [counit_eq_zero_of_mem_weightSpace hg₁ hu₁', zero_smul, zero_smul, zero_mul,
              TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero, add_zero,
              ← mul_smul_comm]
        · rw [TauCeti.Comodule.weightProj_of_mem_of_ne hgg hbt, zero_mul,
            BraidedTensor.toTensor_zero, map_zero, map_zero, map_zero]
          have hm0 : LinearMap.mulLeft K (0 : A) = 0 := LinearMap.ext fun _ ↦ zero_mul _
          rw [hm0, TensorProduct.map_zero_right, LinearMap.zero_apply, add_zero]
  have hcz := TauCeti.Comodule.weightProj_of_mem (comul_mem_weightSpace ha)
  have hstep' := hstep (comul K n a) (comul K n b)
  rw [hcz] at hstep'
  rw [fkLeftDiff_def, fkLeftDiff_def, fkLeftDiff_def, map_mul (comul K n),
    BraidedTensor.toTensorEquiv_apply, BraidedTensor.toTensorEquiv_apply,
    BraidedTensor.toTensorEquiv_apply, hstep', counitLeft_comul, counitLeft_comul]

lemma embedSucc_eq_embedOfInjective {m : ℕ} :
    embedSucc K m = embedOfInjective K Fin.castSuccEmb :=
  algHom_ext fun _ _ ↦ by simp

lemma embedSucc_mem_degSpace {m d : ℕ} {a : FominKirillovAlgebra K m}
    (ha : a ∈ degSpace K m d) : embedSucc K m a ∈ degSpace K (m + 1) d := by
  rw [embedSucc_eq_embedOfInjective]; exact embedOfInjective_mem_degSpace _ ha

lemma fkLeftDiff_embedSucc {m : ℕ} (a : FominKirillovAlgebra K m) :
    fkLeftDiff K (m + 1) (embedSucc K m a) =
      TensorProduct.map (embedSucc K m).toLinearMap (embedSucc K m).toLinearMap
        (fkLeftDiff K m a) := by
  rw [embedSucc_eq_embedOfInjective]; exact fkLeftDiff_embedOfInjective _ a

variable (K) in
/-- Canonical retraction `FK_{m + 1} →ₐ[K] FK_m` killing every star generator `starGen K i` and
acting as the identity on `embedSucc K m`. -/
noncomputable def projPred (m : ℕ) :
    FominKirillovAlgebra K (m + 1) →ₐ[K] FominKirillovAlgebra K m :=
  lift (fun a b ↦ Fin.lastCases 0 (fun i ↦ Fin.lastCases 0 (fun j ↦ gen (K := K) i j) b) a)
    (fun a ↦ a.lastCases (by simp) (fun i ↦ by simp))
    (fun a b ↦ a.lastCases (b.lastCases (by simp) (fun _ ↦ by simp))
      (fun i ↦ b.lastCases (by simp)
        (fun j ↦ by simp only [Fin.lastCases_castSucc]; exact gen_swap i j)))
    (fun {a b} _ ↦ a.lastCases (by simp) (fun i ↦ b.lastCases (by simp) (fun j ↦ by simp)))
    (fun {a b c d} ↦ by
      refine a.lastCases (fun _ _ _ _ _ _ ↦ by simp) (fun i ↦ ?_)
      refine b.lastCases (fun _ _ _ _ _ _ ↦ by simp) (fun j ↦ ?_)
      refine c.lastCases (fun _ _ _ _ _ _ ↦ by simp) (fun k ↦ ?_)
      refine d.lastCases (fun _ _ _ _ _ _ ↦ by simp) (fun l _ _ hac had hbc hbd ↦ ?_)
      simp only [Fin.lastCases_castSucc]
      exact gen_comm_of_disjoint (fun h ↦ hac (congrArg Fin.castSucc h))
        (fun h ↦ had (congrArg Fin.castSucc h))
        (fun h ↦ hbc (congrArg Fin.castSucc h))
        (fun h ↦ hbd (congrArg Fin.castSucc h)))
    (fun {a b c} ↦ by
      refine a.lastCases ?_ (fun i ↦ ?_)
      · refine b.lastCases (fun _ _ _ ↦ by simp) (fun _ ↦ ?_)
        exact c.lastCases (fun _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
      · refine b.lastCases ?_ (fun j ↦ ?_)
        · exact c.lastCases (fun _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
        · refine c.lastCases (fun _ _ _ ↦ by simp) (fun k _ _ _ ↦ ?_)
          simp only [Fin.lastCases_castSucc]
          exact gen_three_term i j k)

variable (K) in
lemma projPred_def (m : ℕ) :
    projPred K m =
      lift (fun a b ↦ Fin.lastCases 0 (fun i ↦ Fin.lastCases 0 (fun j ↦ gen (K := K) i j) b) a)
        (fun a ↦ a.lastCases (by simp) (fun i ↦ by simp))
        (fun a b ↦ a.lastCases (b.lastCases (by simp) (fun _ ↦ by simp))
          (fun i ↦ b.lastCases (by simp)
            (fun j ↦ by simp only [Fin.lastCases_castSucc]; exact gen_swap i j)))
        (fun {a b} _ ↦ a.lastCases (by simp) (fun i ↦ b.lastCases (by simp) (fun j ↦ by simp)))
        (fun {a b c d} ↦ by
          refine a.lastCases (fun _ _ _ _ _ _ ↦ by simp) (fun i ↦ ?_)
          refine b.lastCases (fun _ _ _ _ _ _ ↦ by simp) (fun j ↦ ?_)
          refine c.lastCases (fun _ _ _ _ _ _ ↦ by simp) (fun k ↦ ?_)
          refine d.lastCases (fun _ _ _ _ _ _ ↦ by simp) (fun l _ _ hac had hbc hbd ↦ ?_)
          simp only [Fin.lastCases_castSucc]
          exact gen_comm_of_disjoint (fun h ↦ hac (congrArg Fin.castSucc h))
            (fun h ↦ had (congrArg Fin.castSucc h))
            (fun h ↦ hbc (congrArg Fin.castSucc h))
            (fun h ↦ hbd (congrArg Fin.castSucc h)))
        (fun {a b c} ↦ by
          refine a.lastCases ?_ (fun i ↦ ?_)
          · refine b.lastCases (fun _ _ _ ↦ by simp) (fun _ ↦ ?_)
            exact c.lastCases (fun _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
          · refine b.lastCases ?_ (fun j ↦ ?_)
            · exact c.lastCases (fun _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
            · refine c.lastCases (fun _ _ _ ↦ by simp) (fun k _ _ _ ↦ ?_)
              simp only [Fin.lastCases_castSucc]
              exact gen_three_term i j k) := by
  rw [projPred]

@[simp, grind =] lemma projPred_starGen {m : ℕ} (i : Fin m) : projPred K m (starGen K i) = 0 := by
  rw [starGen_def, projPred, lift_gen]; simp

@[simp, grind =] lemma projPred_gen_castSucc {m : ℕ} (i j : Fin m) :
    projPred K m (gen i.castSucc j.castSucc) = gen i j := by
  rw [projPred, lift_gen]; simp

@[simp, grind =] lemma projPred_embedSucc {m : ℕ} (a : FominKirillovAlgebra K m) :
    projPred K m (embedSucc K m a) = a :=
  AlgHom.congr_fun
    (algHom_ext (f := (projPred K m).comp (embedSucc K m)) (g := AlgHom.id K _) fun _ _ ↦ by simp) a

lemma projPred_cToFK_eq_counit {m : ℕ} (x : CAlg K m) :
    projPred K m (cToFK K m x) = algebraMap K _ (counit K (m + 1) (cToFK K m x)) := by
  obtain ⟨u, rfl⟩ := cMk_surjective x
  induction u using FreeAlgebra.induction with
  | grade0 _ => simp [AlgHom.commutes]
  | grade1 _ => rw [← cGen_def, cToFK_cGen, projPred_starGen, starGen_def, counit_gen, map_zero]
  | add _ _ ihx ihy => simp only [map_add, ihx, ihy]
  | mul _ _ ihx ihy => simp only [map_mul, ihx, ihy]

private lemma cToFK_mem_fpSubalgebra {m : ℕ} (x : CAlg K m) :
    cToFK K m x ∈ fpSubalgebra K m := by
  rw [← cToFK_range]; exact ⟨x, rfl⟩

private lemma mem_span_wordEval_of_mem_fpSubalgebra {m : ℕ} {c : FominKirillovAlgebra K (m + 1)}
    (hc : c ∈ fpSubalgebra K m) :
    c ∈ Submodule.span K (Set.range (wordEval K (m := m))) := by
  rw [← cToFK_range] at hc
  obtain ⟨x, rfl⟩ := hc
  obtain ⟨u, rfl⟩ := cMk_surjective x
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    change cToFK K m (cMk K m (algebraMap K _ r)) ∈ _
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], wordEval_nil⟩)
  | grade1 k =>
    change cToFK K m (cMk K m (FreeAlgebra.ι K k)) ∈ _
    rw [← cGen_def, cToFK_cGen]
    exact Submodule.subset_span ⟨[k], wordEval_singleton k⟩
  | add _ _ ih1 ih2 => simp only [map_add]; exact Submodule.add_mem _ ih1 ih2
  | mul _ _ ih1 ih2 =>
    rw [map_mul, map_mul]
    refine Submodule.span_induction ?_ (by rw [zero_mul]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
      (fun r _ _ h₁ ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h₁) ih1
    rintro _ ⟨w₁, rfl⟩
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun r _ _ h₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r h₁) ih2
    rintro _ ⟨w₂, rfl⟩
    exact Submodule.subset_span ⟨w₁ ++ w₂, wordEval_append w₁ w₂⟩

/-- Homogeneous degree projections `degProj K (m + 1) r` preserve `fpSubalgebra K m`. -/
theorem degProj_mem_fpSubalgebra {m : ℕ} (r : ℕ) {c : FominKirillovAlgebra K (m + 1)}
    (hc : c ∈ fpSubalgebra K m) : degProj K (m + 1) r c ∈ fpSubalgebra K m := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun s _ _ h₁ ↦ by rw [map_smul]; exact Subalgebra.smul_mem _ h₁ s)
    (mem_span_wordEval_of_mem_fpSubalgebra hc)
  rintro _ ⟨w, rfl⟩
  by_cases hr : r = w.length
  · subst hr; rw [degProj_of_mem (wordEval_mem_degSpace w)]; exact wordEval_mem_fpSubalgebra w
  · rw [degProj_of_mem_of_ne hr (wordEval_mem_degSpace w)]; exact zero_mem _

private lemma weightProj_mem_fpSubalgebra {m : ℕ} (g : Equiv.Perm (Fin (m + 1)))
    {c : FominKirillovAlgebra K (m + 1)} (hc : c ∈ fpSubalgebra K m) :
    weightProj K (Equiv.Perm (Fin (m + 1))) (FominKirillovAlgebra K (m + 1)) g c ∈
      fpSubalgebra K m := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun s _ _ h₁ ↦ by rw [map_smul]; exact Subalgebra.smul_mem _ h₁ s)
    (mem_span_wordEval_of_mem_fpSubalgebra hc)
  rintro _ ⟨w, rfl⟩
  by_cases hg : g = (w.map fun i ↦ Equiv.swap i.castSucc (Fin.last m)).prod
  · subst hg
    rw [TauCeti.Comodule.weightProj_of_mem (wordEval_mem_weightSpace w)]
    exact wordEval_mem_fpSubalgebra w
  · rw [TauCeti.Comodule.weightProj_of_mem_of_ne hg (wordEval_mem_weightSpace w)]
    exact zero_mem _

variable (K) in
private noncomputable def cDegProj (m r : ℕ) : CAlg K m →ₗ[K] CAlg K m :=
  (cAlgEquivFPSubalgebra K m).symm.toLinearMap ∘ₗ
    ((degProj K (m + 1) r).comp (fpSubalgebra K m).val.toLinearMap).codRestrict
      (fpSubalgebra K m).toSubmodule
      (fun u ↦ degProj_mem_fpSubalgebra r u.2) ∘ₗ
    (cAlgEquivFPSubalgebra K m).toLinearMap

private lemma cToFK_cDegProj {m : ℕ} (r : ℕ) (x : CAlg K m) :
    cToFK K m (cDegProj K m r x) = degProj K (m + 1) r (cToFK K m x) := by
  rw [← cAlgEquivFPSubalgebra_apply, cDegProj]
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  exact (congrArg Subtype.val ((cAlgEquivFPSubalgebra K m).apply_symm_apply _)).trans
    (congrArg (degProj K (m + 1) r) (cAlgEquivFPSubalgebra_apply x))

private lemma cDegProj_cDegProj {m : ℕ} (r s : ℕ) (x : CAlg K m) :
    cDegProj K m r (cDegProj K m s x) = if r = s then cDegProj K m r x else 0 := by
  apply cToFK_injective
  rw [cToFK_cDegProj, cToFK_cDegProj]
  split_ifs with h
  · subst h; rw [cToFK_cDegProj, degProj_of_mem (degProj_mem_degSpace r _)]
  · rw [degProj_of_mem_of_ne h (degProj_mem_degSpace s _), map_zero]

private lemma cDegProj_zero_apply {m : ℕ} (x : CAlg K m) :
    cDegProj K m 0 x = algebraMap K (CAlg K m) (counit K (m + 1) (cToFK K m x)) := by
  apply cToFK_injective
  rw [cToFK_cDegProj, degProj_zero_eq_counit, AlgHom.commutes]

private lemma exists_finset_sum_cDegProj {m : ℕ} (x : CAlg K m) :
    ∃ N : ℕ, x = ∑ r ∈ Finset.range (N + 1), cDegProj K m r x := by
  obtain ⟨N, hN⟩ := exists_finset_sum_degProj (cToFK K m x)
  refine ⟨N, cToFK_injective ?_⟩
  rw [map_sum]
  exact hN.trans (Finset.sum_congr rfl fun r _ ↦ (cToFK_cDegProj r x).symm)

variable (K) in
private noncomputable def fpToCAlg (m : ℕ) :
    FominKirillovAlgebra K (m + 1) →ₗ[K] CAlg K m :=
  (TensorProduct.rid K (CAlg K m)).toLinearMap ∘ₗ
    (counit K m).toLinearMap.lTensor (CAlg K m) ∘ₗ
    (fpDecompEquiv K m).symm.toLinearMap

private lemma fpToCAlg_cToFK {m : ℕ} (x : CAlg K m) : fpToCAlg K m (cToFK K m x) = x := by
  have h1 : (fpDecompEquiv K m).symm (cToFK K m x) = x ⊗ₜ[K] 1 :=
    (fpDecompEquiv K m).injective (by rw [LinearEquiv.apply_symm_apply, fpDecompEquiv_tmul,
      map_one, mul_one])
  simp [fpToCAlg, h1]

variable (K) in
private noncomputable def cLeftDiff (m : ℕ) :
    CAlg K m →ₗ[K] FominKirillovAlgebra K (m + 1) ⊗[K] CAlg K m :=
  TensorProduct.map LinearMap.id (fpToCAlg K m) ∘ₗ
    fkLeftDiff K (m + 1) ∘ₗ (cToFK K m).toLinearMap

private lemma map_cToFK_cLeftDiff {m : ℕ} (x : CAlg K m) :
    TensorProduct.map LinearMap.id (cToFK K m).toLinearMap (cLeftDiff K m x) =
      fkLeftDiff K (m + 1) (cToFK K m x) := by
  let A := FominKirillovAlgebra K (m + 1)
  let S : Submodule K (A ⊗[K] A) :=
    Submodule.span K {z : A ⊗[K] A | ∃ (u : A) (y : CAlg K m), z = u ⊗ₜ[K] cToFK K m y}
  have hfix : ∀ t ∈ S,
      TensorProduct.map LinearMap.id (cToFK K m).toLinearMap
        (TensorProduct.map LinearMap.id (fpToCAlg K m) t) = t := fun t ht ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
      (fun r _ _ h₁ ↦ by simp only [map_smul, h₁]) ht
    rintro _ ⟨u, y, rfl⟩
    simp [fpToCAlg_cToFK]
  have hword : ∀ w : List (Fin m), fkLeftDiff K (m + 1) (wordEval K w) ∈ S := by
    intro w
    induction w with
    | nil => rw [wordEval_nil, fkLeftDiff_one]; exact Submodule.zero_mem _
    | cons k w ih =>
      rw [wordEval_cons, starGen_def, fkLeftDiff_gen_mul (Fin.castSucc_lt_last k).ne]
      refine Submodule.add_mem _
        (Submodule.subset_span ⟨_, cWordEval K w, by rw [cToFK_cWordEval]⟩) ?_
      refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) ih
      rintro _ ⟨u, y, rfl⟩
      refine Submodule.subset_span
        ⟨NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K)
          (Equiv.swap k.castSucc (Fin.last m)) u, cGen K k * y, ?_⟩
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
        map_mul, cToFK_cGen, starGen_def]
  have hmem : fkLeftDiff K (m + 1) (cToFK K m x) ∈ S := by
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁)
      (mem_span_wordEval_of_mem_fpSubalgebra (cToFK_mem_fpSubalgebra x))
    rintro _ ⟨w, rfl⟩
    exact hword w
  exact hfix _ hmem

variable (K) in
private noncomputable def fpBidegProj (m r s : ℕ) :
    FominKirillovAlgebra K (m + 1) →ₗ[K] FominKirillovAlgebra K (m + 1) :=
  (fpDecompEquiv K m).toLinearMap ∘ₗ
    TensorProduct.map (cDegProj K m r) (degProj K m s) ∘ₗ
    (fpDecompEquiv K m).symm.toLinearMap

private lemma fpBidegProj_mul {m : ℕ} (r s : ℕ) (x : CAlg K m) (b : FominKirillovAlgebra K m) :
    fpBidegProj K m r s (cToFK K m x * embedSucc K m b) =
      cToFK K m (cDegProj K m r x) * embedSucc K m (degProj K m s b) := by
  rw [← fpDecompEquiv_tmul, fpBidegProj, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul, fpDecompEquiv_tmul]

private lemma fpBidegProj_mem_degSpace {m : ℕ} (r s : ℕ) (a : FominKirillovAlgebra K (m + 1)) :
    fpBidegProj K m r s a ∈ degSpace K (m + 1) (r + s) := by
  rw [fpBidegProj, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe]
  induction (fpDecompEquiv K m).symm a using TensorProduct.inductionOn with
  | tmul x b =>
    rw [TensorProduct.map_tmul, fpDecompEquiv_tmul, cToFK_cDegProj]
    exact mul_mem_degSpace (degProj_mem_degSpace r _)
      (embedSucc_mem_degSpace (degProj_mem_degSpace s _))
  | add _ _ h₁ h₂ => simp only [map_add]; exact Submodule.add_mem _ h₁ h₂

private lemma fpBidegProj_fpBidegProj {m : ℕ} (r₁ s₁ r₂ s₂ : ℕ)
    (a : FominKirillovAlgebra K (m + 1)) :
    fpBidegProj K m r₁ s₁ (fpBidegProj K m r₂ s₂ a) =
      if r₁ = r₂ ∧ s₁ = s₂ then fpBidegProj K m r₁ s₁ a else 0 := by
  change fpDecompEquiv K m (TensorProduct.map (cDegProj K m r₁) (degProj K m s₁)
    ((fpDecompEquiv K m).symm (fpDecompEquiv K m
      (TensorProduct.map (cDegProj K m r₂) (degProj K m s₂)
        ((fpDecompEquiv K m).symm a))))) = _
  rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  by_cases hr : r₁ = r₂
  · subst hr
    have hc : (cDegProj K m r₁).comp (cDegProj K m r₁) = cDegProj K m r₁ :=
      LinearMap.ext fun u ↦ by rw [LinearMap.comp_apply, cDegProj_cDegProj, ite_eq_left rfl]
    by_cases hs : s₁ = s₂
    · subst hs
      have hd : (degProj K m s₁).comp (degProj K m s₁) = degProj K m s₁ :=
        LinearMap.ext fun v ↦ degProj_of_mem (degProj_mem_degSpace s₁ v)
      rw [hc, hd, ite_eq_left ⟨rfl, rfl⟩]; rfl
    · have hd : (degProj K m s₁).comp (degProj K m s₂) = 0 :=
        LinearMap.ext fun v ↦ degProj_of_mem_of_ne hs (degProj_mem_degSpace s₂ v)
      rw [hd, TensorProduct.map_zero_right, LinearMap.zero_apply, map_zero,
        ite_eq_right (fun h ↦ hs h.2)]
  · have hc : (cDegProj K m r₁).comp (cDegProj K m r₂) = 0 :=
      LinearMap.ext fun u ↦ by
        rw [LinearMap.comp_apply, cDegProj_cDegProj, ite_eq_right hr, LinearMap.zero_apply]
    rw [hc, TensorProduct.map_zero_left, LinearMap.zero_apply, map_zero,
      ite_eq_right (fun h ↦ hr h.1)]

private lemma sum_fpBidegProj_of_mem_degSpace {m d : ℕ} {a : FominKirillovAlgebra K (m + 1)}
    (ha : a ∈ degSpace K (m + 1) d) :
    a = ∑ r ∈ Finset.range (d + 1), fpBidegProj K m r (d - r) a := by
  have hsum_single : ∀ {r s N : ℕ} (hr : r ≤ N) (hs : s ≤ N) (w : FominKirillovAlgebra K (m + 1)),
      fpBidegProj K m r s w =
        ∑ r' ∈ Finset.range (N + 1), ∑ s' ∈ Finset.range (N + 1),
          fpBidegProj K m r' s' (fpBidegProj K m r s w) := fun {r s N} hr hs w ↦ by
    rw [Finset.sum_eq_single r
      (fun r' _ hr' ↦ Finset.sum_eq_zero fun s' _ ↦ by
        rw [fpBidegProj_fpBidegProj, ite_eq_right (fun h ↦ hr' h.1)])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) h),
      Finset.sum_eq_single s
      (fun s' _ hs' ↦ by rw [fpBidegProj_fpBidegProj, ite_eq_right (fun h ↦ hs' h.2)])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) h),
      fpBidegProj_fpBidegProj, ite_eq_left ⟨rfl, rfl⟩]
  have hmono : ∀ {M N : ℕ} (hMN : M ≤ N) {w : FominKirillovAlgebra K (m + 1)},
      w = ∑ r ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1), fpBidegProj K m r s w →
      w = ∑ r ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1), fpBidegProj K m r s w := by
    intro M N hMN w hw
    conv_lhs => rw [hw]
    have hstep : ∀ r ∈ Finset.range (M + 1), ∀ s ∈ Finset.range (M + 1),
        fpBidegProj K m r s w =
          ∑ r' ∈ Finset.range (N + 1), ∑ s' ∈ Finset.range (N + 1),
            fpBidegProj K m r' s' (fpBidegProj K m r s w) := fun r hr s hs ↦
      hsum_single (by have := Finset.mem_range.mp hr; omega)
        (by have := Finset.mem_range.mp hs; omega) w
    rw [Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ hstep r hr s hs,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    simp_rw [← map_sum, ← hw]
  have hex : ∀ w : FominKirillovAlgebra K (m + 1),
      ∃ M : ℕ, w = ∑ r ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1),
        fpBidegProj K m r s w := by
    intro w
    obtain ⟨z, rfl⟩ := (fpDecompEquiv K m).surjective w
    induction z using TensorProduct.inductionOn with
    | tmul x b =>
      obtain ⟨N₁, hx⟩ := exists_finset_sum_cDegProj x
      obtain ⟨N₂, hb⟩ := exists_finset_sum_degProj b
      set M := max N₁ N₂
      refine ⟨M, ?_⟩
      have hx' : fpDecompEquiv K m (x ⊗ₜ[K] b) =
          ∑ r ∈ Finset.range (N₁ + 1), ∑ s ∈ Finset.range (N₂ + 1),
            fpBidegProj K m r s (fpDecompEquiv K m (x ⊗ₜ[K] b)) := by
        conv_lhs => rw [hx, hb]
        simp_rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, fpDecompEquiv_tmul,
          fpBidegProj_mul]
      have hcell : ∀ r ∈ Finset.range (N₁ + 1), ∀ s ∈ Finset.range (N₂ + 1),
          fpBidegProj K m r s (fpDecompEquiv K m (x ⊗ₜ[K] b)) =
            ∑ r' ∈ Finset.range (M + 1), ∑ s' ∈ Finset.range (M + 1),
              fpBidegProj K m r' s' (fpBidegProj K m r s (fpDecompEquiv K m (x ⊗ₜ[K] b))) :=
        fun r hr s hs ↦
          hsum_single (N := M)
            (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) (le_max_left N₁ N₂))
            (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) (le_max_right N₁ N₂)) _
      conv_lhs => rw [hx']
      rw [Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ hcell r hr s hs,
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      simp_rw [← map_sum, ← hx']
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨M₁, h₁⟩ := ih₁; obtain ⟨M₂, h₂⟩ := ih₂
      refine ⟨max M₁ M₂, ?_⟩
      simp_rw [map_add, Finset.sum_add_distrib]
      rw [← hmono (le_max_left _ _) h₁, ← hmono (le_max_right _ _) h₂]
  obtain ⟨M, hM⟩ := hex a
  have haN := hmono (le_max_left M d) hM
  set N := max M d
  conv_lhs => rw [← degProj_of_mem ha, haN, map_sum]
  have hrow : ∀ r ∈ Finset.range (N + 1),
      degProj K (m + 1) d (∑ s ∈ Finset.range (N + 1), fpBidegProj K m r s a) =
        if r ≤ d then fpBidegProj K m r (d - r) a else 0 := fun r _ ↦ by
    rw [map_sum]
    split_ifs with hrd
    · rw [Finset.sum_eq_single (d - r)]
      · have hmem : fpBidegProj K m r (d - r) a ∈ degSpace K (m + 1) d := by
          have := fpBidegProj_mem_degSpace r (d - r) a
          rwa [Nat.add_sub_of_le hrd] at this
        exact degProj_of_mem hmem
      · intro s _ hs
        exact degProj_of_mem_of_ne (by omega : d ≠ r + s) (fpBidegProj_mem_degSpace r s a)
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · exact Finset.sum_eq_zero fun s _ ↦
        degProj_of_mem_of_ne (by omega : d ≠ r + s) (fpBidegProj_mem_degSpace r s a)
  rw [Finset.sum_congr rfl hrow,
    ← Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1))
      (fun r _ hr ↦ ite_eq_right (by rw [Finset.mem_range] at hr; omega))]
  exact Finset.sum_congr rfl fun r hr ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))

/-- For `n ≤ 2` and `d ≥ 2`, `FominKirillovAlgebra K n` has trivial degree-`d` component. -/
theorem degSpace_eq_bot_of_le_two {n d : ℕ} (hn : n ≤ 2) (hd : 2 ≤ d) :
    degSpace K n d = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot]
  have hedge : ∀ e₁ e₂ : Edge n, gen (K := K) e₁.fst e₁.snd * gen e₂.fst e₂.snd = 0 := by
    intro e₁ e₂
    have h1 : e₁.fst = e₂.fst := Fin.ext (by have := e₁.lt; have := e₂.lt; omega)
    have h2 : e₁.snd = e₂.snd := Fin.ext (by have := e₁.lt; have := e₂.lt; omega)
    rw [h1, h2, gen_mul_self]
  have hrep : ∀ x : FominKirillovAlgebra K n,
      ∃ (r : K) (v : GenSpace K n), x = algebraMap K _ r + ι K n v := by
    intro x
    induction x using FominKirillovAlgebra.inductionOn with
    | algebraMap r => exact ⟨r, 0, by simp⟩
    | @gen i j _ => exact ⟨0, GenSpace.gen i j, by simp [gen_def]⟩
    | add _ _ ih₁ ih₂ =>
      obtain ⟨r₁, v₁, rfl⟩ := ih₁; obtain ⟨r₂, v₂, rfl⟩ := ih₂
      exact ⟨r₁ + r₂, v₁ + v₂, by simp only [map_add]; abel⟩
    | mul _ _ ih₁ ih₂ =>
      obtain ⟨r₁, v₁, rfl⟩ := ih₁; obtain ⟨r₂, v₂, rfl⟩ := ih₂
      have hv_expand : ∀ v : GenSpace K n,
          ι K n v = ∑ e ∈ v.toFinsupp.support, v.toFinsupp e • gen (K := K) e.fst e.snd := by
        intro v
        have hv : v = ∑ e ∈ v.toFinsupp.support, v.toFinsupp e • GenSpace.gen e.fst e.snd := by
          apply (GenSpace.equivFinsupp K n).injective
          rw [map_sum, GenSpace.equivFinsupp_apply]
          conv_lhs => rw [← Finsupp.sum_single v.toFinsupp, Finsupp.sum]
          exact Finset.sum_congr rfl fun e _ ↦ by simp [GenSpace.gen_of_lt e.lt]
        conv_lhs => rw [hv, map_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by rw [map_smul, gen_def]
      have hvv : ι K n v₁ * ι K n v₂ = 0 := by
        rw [hv_expand v₁, hv_expand v₂, Finset.sum_mul]
        refine Finset.sum_eq_zero fun e₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun e₂ _ ↦ ?_
        rw [smul_mul_smul_comm, hedge e₁ e₂, smul_zero]
      refine ⟨r₁ * r₂, r₁ • v₂ + r₂ • v₁, ?_⟩
      simp only [add_mul, mul_add, hvv, add_zero, map_mul, map_add, map_smul]
      rw [← Algebra.commutes r₂ (ι K n v₁), ← Algebra.smul_def r₂ (ι K n v₁),
        ← Algebra.smul_def r₁ (ι K n v₂)]
      abel_nf
  obtain ⟨r, v, rfl⟩ := hrep a
  rw [← degProj_of_mem ha, map_add,
    degProj_of_mem_of_ne (by omega : d ≠ 0) (algebraMap_mem_degSpace_zero r),
    degProj_of_mem_of_ne (by omega : d ≠ 1) (ι_mem_degSpace v), add_zero]

/-- Base case: for `n ≤ 2` and `d ≥ 2`, `Δ_{1, d - 1}` is vacuously injective on `degSpace K n d`.
-/
theorem ker_comulDegComp_one_of_le_two {n d : ℕ} (hn : n ≤ 2) (hd : 2 ≤ d)
    {a : FominKirillovAlgebra K n} (ha : a ∈ degSpace K n d) : a = 0 := by
  rw [degSpace_eq_bot_of_le_two hn hd] at ha
  simpa using ha

end RingLevel

section RingLevelDecompHelpers

variable {K : Type*} [CommRing K]

private lemma fpBidegProj_fpDecompEquiv {m r s : ℕ}
    (z : CAlg K m ⊗[K] FominKirillovAlgebra K m) :
    fpBidegProj K m r s (fpDecompEquiv K m z) =
      fpDecompEquiv K m (TensorProduct.map (cDegProj K m r) (degProj K m s) z) := by
  rw [fpBidegProj, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

variable (K) in
private noncomputable def cWtProj (m : ℕ)
    (g : Equiv.Perm (Fin (m + 1))) : CAlg K m →ₗ[K] CAlg K m :=
  (cAlgEquivFPSubalgebra K m).symm.toLinearMap ∘ₗ
    ((weightProj K (Equiv.Perm (Fin (m + 1))) (FominKirillovAlgebra K (m + 1)) g).comp
      (fpSubalgebra K m).val.toLinearMap).codRestrict
      (fpSubalgebra K m).toSubmodule
      (fun u ↦ weightProj_mem_fpSubalgebra g u.2) ∘ₗ
    (cAlgEquivFPSubalgebra K m).toLinearMap

private lemma cToFK_cWtProj {m : ℕ} (g : Equiv.Perm (Fin (m + 1))) (y : CAlg K m) :
    cToFK K m (cWtProj K m g y) =
      weightProj K (Equiv.Perm (Fin (m + 1))) (FominKirillovAlgebra K (m + 1)) g (cToFK K m y) := by
  rw [← cAlgEquivFPSubalgebra_apply, cWtProj]
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  exact (congrArg Subtype.val ((cAlgEquivFPSubalgebra K m).apply_symm_apply _)).trans
    (congrArg (weightProj K (Equiv.Perm (Fin (m + 1))) (FominKirillovAlgebra K (m + 1)) g)
      (cAlgEquivFPSubalgebra_apply y))

variable (K) in
private noncomputable def fpTerm1Map (m d r : ℕ) :
    CAlg K m ⊗[K] FominKirillovAlgebra K m →ₗ[K]
      FominKirillovAlgebra K (m + 1) ⊗[K] FominKirillovAlgebra K (m + 1) :=
  TensorProduct.map LinearMap.id (fpDecompEquiv K m).toLinearMap ∘ₗ
    (TensorProduct.assoc K (FominKirillovAlgebra K (m + 1)) (CAlg K m)
      (FominKirillovAlgebra K m)).toLinearMap ∘ₗ
    TensorProduct.map (cLeftDiff K m ∘ₗ cDegProj K m r) (degProj K m (d - r))

variable (K) in
private noncomputable def fpTerm2Map (m d r : ℕ)
    (g : Equiv.Perm (Fin (m + 1))) :
    CAlg K m ⊗[K] FominKirillovAlgebra K m →ₗ[K]
      FominKirillovAlgebra K (m + 1) ⊗[K] FominKirillovAlgebra K (m + 1) :=
  TensorProduct.map
    (NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K) g).toLinearMap
    (fpDecompEquiv K m).toLinearMap ∘ₗ
  (TensorProduct.assoc K (FominKirillovAlgebra K (m + 1)) (CAlg K m)
    (FominKirillovAlgebra K m)).toLinearMap ∘ₗ
  (TensorProduct.comm K (CAlg K m) (FominKirillovAlgebra K (m + 1))).toLinearMap.rTensor
    (FominKirillovAlgebra K m) ∘ₗ
  (TensorProduct.assoc K (CAlg K m) (FominKirillovAlgebra K (m + 1))
    (FominKirillovAlgebra K m)).symm.toLinearMap ∘ₗ
  TensorProduct.map (cWtProj K m g ∘ₗ cDegProj K m r)
    (TensorProduct.map (embedSucc K m).toLinearMap LinearMap.id ∘ₗ
      fkLeftDiff K m ∘ₗ degProj K m (d - r))

private lemma fpTerm2Map_tmul {m d r : ℕ} (g : Equiv.Perm (Fin (m + 1)))
    (x : CAlg K m) (b : FominKirillovAlgebra K m) :
    fpTerm2Map K m d r g (x ⊗ₜ[K] b) =
      TensorProduct.map
        (NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K) g).toLinearMap
        (LinearMap.mulLeft K
          (weightProj K (Equiv.Perm (Fin (m + 1))) (FominKirillovAlgebra K (m + 1)) g
            (cToFK K m (cDegProj K m r x))))
        (fkLeftDiff K (m + 1) (embedSucc K m (degProj K m (d - r) b))) := by
  rw [fkLeftDiff_embedSucc, ← cToFK_cWtProj g (cDegProj K m r x)]
  simp only [fpTerm2Map, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul]
  induction fkLeftDiff K m (degProj K m (d - r) b) using TensorProduct.inductionOn with
  | tmul u v => simp [fpDecompEquiv_tmul]
  | add _ _ j₁ j₂ => simp only [map_add, TensorProduct.tmul_add, j₁, j₂]

private lemma fkLeftDiff_fpBidegProj_decomp {m d r : ℕ}
    (z : CAlg K m ⊗[K] FominKirillovAlgebra K m) :
    fkLeftDiff K (m + 1) (fpBidegProj K m r (d - r) (fpDecompEquiv K m z)) =
      fpTerm1Map K m d r z +
      ∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))), fpTerm2Map K m d r g z := by
  let G := Equiv.Perm (Fin (m + 1))
  induction z using TensorProduct.inductionOn with
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, Finset.sum_add_distrib]; abel
  | tmul x b =>
    rw [fpDecompEquiv_tmul, fpBidegProj_mul]
    set cr := cToFK K m (cDegProj K m r x)
    set br := degProj K m (d - r) b
    have hcr_wt : cr = ∑ g ∈ (Finset.univ : Finset G),
        weightProj K G (FominKirillovAlgebra K (m + 1)) g cr := by
      conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) cr,
        Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      exact Finset.sum_congr rfl fun g _ ↦ weightDecomposition_apply cr g
    have h1 : fkLeftDiff K (m + 1) (cr * embedSucc K m br) =
        TensorProduct.map LinearMap.id (LinearMap.mulRight K (embedSucc K m br))
          (fkLeftDiff K (m + 1) cr) +
        ∑ g ∈ (Finset.univ : Finset G),
          TensorProduct.map
            (NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K) g).toLinearMap
            (LinearMap.mulLeft K (weightProj K G (FominKirillovAlgebra K (m + 1)) g cr))
            (fkLeftDiff K (m + 1) (embedSucc K m br)) := by
      conv_lhs => rw [hcr_wt, Finset.sum_mul, map_sum]
      rw [Finset.sum_congr rfl fun g _ ↦
        fkLeftDiff_mul_of_mem_weightSpace (weightProj_mem_weightSpace g cr) (embedSucc K m br),
        Finset.sum_add_distrib, ← map_sum, ← map_sum, ← hcr_wt]
    rw [h1]
    congr 1
    · have hL : ∀ t : FominKirillovAlgebra K (m + 1) ⊗[K] CAlg K m,
          TensorProduct.map LinearMap.id (LinearMap.mulRight K (embedSucc K m br))
            (TensorProduct.map LinearMap.id (cToFK K m).toLinearMap t) =
          TensorProduct.map LinearMap.id (fpDecompEquiv K m).toLinearMap
            (TensorProduct.assoc K (FominKirillovAlgebra K (m + 1)) (CAlg K m)
                (FominKirillovAlgebra K m) (t ⊗ₜ[K] br)) := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul u y => simp [fpDecompEquiv_tmul]
        | add _ _ j₁ j₂ => simp only [TensorProduct.add_tmul, map_add, j₁, j₂]
      simp only [fpTerm1Map, TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        ← hL, map_cToFK_cLeftDiff, cr, br]
    · exact Finset.sum_congr rfl fun g _ ↦ (fpTerm2Map_tmul g x b).symm

private lemma fpTerm2Map_bideg {m d r k : ℕ} (z : CAlg K m ⊗[K] FominKirillovAlgebra K m) :
    TensorProduct.map LinearMap.id (fpBidegProj K m k (d - 1 - k))
      (∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))), fpTerm2Map K m d r g z) =
      if r = k ∧ k + 1 ≤ d then
        ∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))), fpTerm2Map K m d r g z
      else 0 := by
  let G := Equiv.Perm (Fin (m + 1))
  induction z using TensorProduct.inductionOn with
  | add _ _ ih₁ ih₂ =>
    simp only [map_add, Finset.sum_add_distrib, ih₁, ih₂]; split_ifs <;> simp
  | tmul x b =>
    rw [map_sum]
    have hsummand : ∀ g ∈ (Finset.univ : Finset G),
        TensorProduct.map LinearMap.id (fpBidegProj K m k (d - 1 - k))
            (fpTerm2Map K m d r g (x ⊗ₜ[K] b)) =
          if r = k ∧ k + 1 ≤ d then fpTerm2Map K m d r g (x ⊗ₜ[K] b) else 0 := by
      intro g _
      rw [fpTerm2Map_tmul]
      by_cases hdr : d - r = 0
      · have h0b : fkLeftDiff K (m + 1) (embedSucc K m (degProj K m (d - r) b)) = 0 := by
          rw [hdr, degProj_zero_eq_counit, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
            map_smul, fkLeftDiff_one, smul_zero]
        rw [h0b, map_zero, map_zero, ite_eq_right (by omega)]
      · have h1dr : 1 ≤ d - r := by omega
        have hyg_deg : cDegProj K m k (cWtProj K m g (cDegProj K m r x)) =
            if r = k then cWtProj K m g (cDegProj K m r x) else 0 := by
          apply cToFK_injective
          rw [cToFK_cDegProj, cToFK_cWtProj, cToFK_cDegProj]
          have hcg_deg : weightProj K G (FominKirillovAlgebra K (m + 1)) g
              (degProj K (m + 1) r (cToFK K m x)) ∈ degSpace K (m + 1) r :=
            weightProj_mem_degSpace g (degProj_mem_degSpace r _)
          split_ifs with hrk
          · subst hrk; rw [cToFK_cWtProj, cToFK_cDegProj]; exact degProj_of_mem hcg_deg
          · rw [map_zero]; exact degProj_of_mem_of_ne (Ne.symm hrk) hcg_deg
        rw [← cToFK_cWtProj g (cDegProj K m r x), fkLeftDiff_embedSucc,
          fkLeftDiff_eq_comulDegComp h1dr (degProj_mem_degSpace (d - r) b), comulDegComp_def]
        induction BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin m))
            (FominKirillovAlgebra K m) (FominKirillovAlgebra K m)
            (comul K m (degProj K m (d - r) b)) using TensorProduct.inductionOn with
        | add _ _ j₁ j₂ => simp only [map_add, j₁, j₂]; split_ifs <;> simp
        | tmul u v =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
            LinearMap.mulLeft_apply, fpBidegProj_mul, hyg_deg]
          by_cases hrk : r = k
          · subst hrk
            rw [ite_eq_left rfl, ite_eq_left ⟨rfl, by omega⟩,
              show d - 1 - r = d - r - 1 by omega,
              degProj_of_mem (degProj_mem_degSpace (d - r - 1) v)]
          · rw [ite_eq_right hrk, ite_eq_right (fun h ↦ hrk h.1), map_zero, zero_mul,
              TensorProduct.tmul_zero]
    rw [Finset.sum_congr rfl hsummand]
    split_ifs with hcond
    · rfl
    · exact Finset.sum_const_zero

private lemma projPred_cDegProj_one {m : ℕ} (x : CAlg K m) :
    projPred K m (cToFK K m (cDegProj K m 1 x)) = 0 := by
  rw [cToFK_cDegProj]
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂, add_zero])
    (fun s _ _ h₁ ↦ by simp only [map_smul, h₁, smul_zero])
    (mem_span_wordEval_of_mem_fpSubalgebra (cToFK_mem_fpSubalgebra x))
  rintro _ ⟨w, rfl⟩
  cases w with
  | nil =>
    rw [wordEval_nil, degProj_of_mem_of_ne one_ne_zero one_mem_degSpace, map_zero]
  | cons k w' =>
    cases w' with
    | nil =>
      rw [wordEval_singleton, degProj_of_mem (starGen_mem_degSpace k), projPred_starGen]
    | cons l w'' =>
      rw [degProj_of_mem_of_ne (by simp : (1 : ℕ) ≠ (k :: l :: w'').length)
        (wordEval_mem_degSpace _), map_zero]

end RingLevelDecompHelpers

/-! ### 2. Field-Level Fomin–Procesi Inductive Lift -/

section FieldLevel

variable {K : Type*} [Field K]

private lemma cLeftDiff_cDegProj_deg {m : ℕ} (r k : ℕ) (x : CAlg K m) :
    TensorProduct.map LinearMap.id (cDegProj K m k) (cLeftDiff K m (cDegProj K m r x)) =
      if r = k + 1 then cLeftDiff K m (cDegProj K m r x) else 0 := by
  apply tensorMap_injective_of_injective (f := LinearMap.id)
    (g := (cToFK K m).toLinearMap) Function.injective_id cToFK_injective
  have hcomm : (cToFK K m).toLinearMap.comp (cDegProj K m k) =
      (degProj K (m + 1) k).comp (cToFK K m).toLinearMap :=
    LinearMap.ext fun y ↦ cToFK_cDegProj k y
  have hfact : TensorProduct.map (LinearMap.id (R := K) (M := FominKirillovAlgebra K (m + 1)))
      (degProj K (m + 1) k ∘ₗ (cToFK K m).toLinearMap) =
      TensorProduct.map LinearMap.id (degProj K (m + 1) k) ∘ₗ
        TensorProduct.map LinearMap.id (cToFK K m).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, hcomm,
    hfact, LinearMap.comp_apply, map_cToFK_cLeftDiff, cToFK_cDegProj]
  by_cases hr0 : r = 0
  · subst hr0
    have hnil : fkLeftDiff K (m + 1) (degProj K (m + 1) 0 (cToFK K m x)) = 0 := by
      rw [degProj_zero_eq_counit, Algebra.algebraMap_eq_smul_one, map_smul, fkLeftDiff_one,
        smul_zero]
    rw [ite_eq_right (Nat.succ_ne_zero k).symm, map_zero, hnil, map_zero]
  · have hcd := degProj_mem_degSpace r (cToFK K m x)
    rw [fkLeftDiff_eq_comulDegComp (by omega : 1 ≤ r) hcd, comulDegComp_def,
      ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
    by_cases hrk : r = k + 1
    · subst hrk
      have hidem : (degProj K (m + 1) k).comp (degProj K (m + 1) (k + 1 - 1)) =
          degProj K (m + 1) (k + 1 - 1) :=
        LinearMap.ext fun u ↦ degProj_of_mem (degProj_mem_degSpace k u)
      rw [ite_eq_left rfl, map_cToFK_cLeftDiff, cToFK_cDegProj,
        fkLeftDiff_eq_comulDegComp (by omega : 1 ≤ k + 1) hcd, comulDegComp_def, hidem]
    · have hne : k ≠ r - 1 := by omega
      have h0' : (degProj K (m + 1) k).comp (degProj K (m + 1) (r - 1)) = 0 :=
        LinearMap.ext fun u ↦ degProj_of_mem_of_ne hne (degProj_mem_degSpace (r - 1) u)
      rw [ite_eq_right hrk, map_zero, h0', TensorProduct.map_zero_right, LinearMap.zero_apply]

private lemma fpTerm1Map_bideg {m d r k : ℕ} (hkd : k + 1 ≤ d)
    (z : CAlg K m ⊗[K] FominKirillovAlgebra K m) :
    TensorProduct.map LinearMap.id (fpBidegProj K m k (d - 1 - k)) (fpTerm1Map K m d r z) =
      if r = k + 1 then fpTerm1Map K m d r z else 0 := by
  induction z using TensorProduct.inductionOn with
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; split_ifs <;> simp
  | tmul x b =>
    have hterm : ∀ t : FominKirillovAlgebra K (m + 1) ⊗[K] CAlg K m,
        TensorProduct.map LinearMap.id (fpBidegProj K m k (d - 1 - k))
          (TensorProduct.map LinearMap.id (fpDecompEquiv K m).toLinearMap
            (TensorProduct.assoc K (FominKirillovAlgebra K (m + 1)) (CAlg K m)
                (FominKirillovAlgebra K m) (t ⊗ₜ[K] degProj K m (d - r) b))) =
        TensorProduct.map LinearMap.id (fpDecompEquiv K m).toLinearMap
          (TensorProduct.assoc K (FominKirillovAlgebra K (m + 1)) (CAlg K m)
              (FominKirillovAlgebra K m)
            (TensorProduct.map LinearMap.id (cDegProj K m k) t ⊗ₜ[K]
              degProj K m (d - 1 - k) (degProj K m (d - r) b))) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul u y => simp [fpBidegProj_mul]
      | add _ _ j₁ j₂ => simp only [TensorProduct.add_tmul, map_add, j₁, j₂]
    simp only [fpTerm1Map, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      hterm, cLeftDiff_cDegProj_deg r k x]
    by_cases hrk : r = k + 1
    · subst hrk
      rw [ite_eq_left rfl, ite_eq_left rfl, show d - 1 - k = d - (k + 1) by omega,
        degProj_of_mem (degProj_mem_degSpace _ b)]
    · rw [ite_eq_right hrk, ite_eq_right hrk, TensorProduct.zero_tmul, map_zero, map_zero]

private lemma cLeftDiff_cDegProj_one {m : ℕ} (x : CAlg K m) :
    cLeftDiff K m (cDegProj K m 1 x) =
      cToFK K m (cDegProj K m 1 x) ⊗ₜ[K] (1 : CAlg K m) := by
  apply tensorMap_injective_of_injective (f := LinearMap.id)
    (g := (cToFK K m).toLinearMap) Function.injective_id cToFK_injective
  rw [map_cToFK_cLeftDiff, TensorProduct.map_tmul, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, map_one, cToFK_cDegProj,
    fkLeftDiff_eq_comulDegComp le_rfl (degProj_mem_degSpace 1 _),
    comulDegComp_zero_right (degProj_mem_degSpace 1 _)]

private lemma projPred_fkLeftDiff_fpBidegProj_zero {m d j : ℕ} (hd : 2 ≤ d)
    (z₀ : CAlg K m ⊗[K] FominKirillovAlgebra K m) :
    TensorProduct.map (projPred K m).toLinearMap
      ((projPred K m).toLinearMap ∘ₗ fpBidegProj K m 0 (d - 1))
      (fkLeftDiff K (m + 1) (fpBidegProj K m j (d - j) (fpDecompEquiv K m z₀))) =
      if j = 0 then fkLeftDiff K m (projPred K m (fpBidegProj K m 0 d (fpDecompEquiv K m z₀)))
      else 0 := by
  let G := Equiv.Perm (Fin (m + 1))
  have hsplit : TensorProduct.map (projPred K m).toLinearMap
      ((projPred K m).toLinearMap ∘ₗ fpBidegProj K m 0 (d - 1)) =
      TensorProduct.map (projPred K m).toLinearMap (projPred K m).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (fpBidegProj K m 0 (d - 1)) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  rw [hsplit, LinearMap.comp_apply, fkLeftDiff_fpBidegProj_decomp z₀, map_add]
  have hc := fpTerm1Map_bideg (m := m) (d := d) (r := j) (k := 0) (by omega) z₀
  have ht := fpTerm2Map_bideg (m := m) (d := d) (r := j) (k := 0) z₀
  rw [Nat.sub_zero] at hc ht
  rw [hc, ht, map_add]
  by_cases hj0 : j = 0
  · subst hj0
    rw [ite_eq_right (by omega), map_zero, zero_add, ite_eq_left ⟨rfl, by omega⟩, ite_eq_left rfl]
    clear hc ht
    induction z₀ using TensorProduct.inductionOn with
    | add _ _ j₁ j₂ => simp only [map_add, Finset.sum_add_distrib, j₁, j₂]
    | tmul x b =>
      rw [map_sum, fpDecompEquiv_tmul, fpBidegProj_mul, cDegProj_zero_apply,
        AlgHom.commutes, ← Algebra.smul_def, map_smul, projPred_embedSucc, map_smul]
      have h1wt : cToFK K m (cDegProj K m 0 x) =
          counit K (m + 1) (cToFK K m x) • (1 : FominKirillovAlgebra K (m + 1)) := by
        rw [cToFK_cDegProj, degProj_zero_eq_counit, Algebra.algebraMap_eq_smul_one]
      rw [Finset.sum_eq_single (1 : G)]
      · rw [fpTerm2Map_tmul, Nat.sub_zero, h1wt,
          TauCeti.Comodule.weightProj_of_mem
            (Submodule.smul_mem _ _ NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace),
          fkLeftDiff_embedSucc]
        induction fkLeftDiff K m (degProj K m d b) using TensorProduct.inductionOn with
        | add _ _ k₁ k₂ => simp only [map_add, k₁, k₂, smul_add]
        | tmul u v =>
          simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
            NicholsAlgebra.IsYDAlgebra.actAlgHom_apply, NicholsAlgebra.single_one_one_smul,
            LinearMap.mulLeft_apply, smul_mul_assoc, one_mul, projPred_embedSucc, map_smul,
            TensorProduct.tmul_smul]
      · intro g _ hg1
        rw [fpTerm2Map_tmul, h1wt,
          TauCeti.Comodule.weightProj_of_mem_of_ne hg1
            (Submodule.smul_mem _ _ NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace)]
        have hm0 : LinearMap.mulLeft K (0 : FominKirillovAlgebra K (m + 1)) = 0 :=
          LinearMap.ext fun _ ↦ zero_mul _
        rw [hm0, TensorProduct.map_zero_right, LinearMap.zero_apply, map_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [show (if j = 0 ∧ 0 + 1 ≤ d then ∑ g ∈ (Finset.univ : Finset G), fpTerm2Map K m d j g z₀
        else 0) = 0 from ite_eq_right (fun h ↦ hj0 h.1),
      map_zero, add_zero, ite_eq_right hj0]
    by_cases hj1 : j = 1
    · subst hj1
      rw [ite_eq_left rfl]
      clear hc ht
      induction z₀ using TensorProduct.inductionOn with
      | add _ _ j₁ j₂ => simp only [map_add, j₁, j₂, add_zero]
      | tmul x b =>
        simp only [fpTerm1Map, TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.id_apply, cLeftDiff_cDegProj_one x, TensorProduct.assoc_tmul,
          AlgHom.toLinearMap_apply, fpDecompEquiv_tmul, map_one, one_mul, projPred_embedSucc,
          projPred_cDegProj_one x, TensorProduct.zero_tmul]
    · rw [ite_eq_right hj1, map_zero]

/-- **Fomin–Procesi inductive lift of `ker(Δ_{1, d - 1}) = 0`**:
over a field `K`, for `d ≥ 2`, if `comulDegComp K (m + 1) 1 (k - 1)` has trivial kernel on
`fpSubalgebra K m ∩ degSpace K (m + 1) k` for all `2 ≤ k ≤ d` and `comulDegComp K m 1 (k - 1)` has
trivial kernel on `degSpace K m k` for all `2 ≤ k ≤ d`, then `comulDegComp K (m + 1) 1 (d - 1)` has
trivial kernel on all of `degSpace K (m + 1) d`. -/
theorem ker_comulDegComp_one_succ {m d : ℕ} (hd : 2 ≤ d)
    (hC : ∀ k, 2 ≤ k → k ≤ d →
      ∀ c ∈ fpSubalgebra K m, c ∈ degSpace K (m + 1) k →
        comulDegComp K (m + 1) 1 (k - 1) c = 0 → c = 0)
    (hB : ∀ k, 2 ≤ k → k ≤ d →
      ∀ b ∈ degSpace K m k, comulDegComp K m 1 (k - 1) b = 0 → b = 0)
    {a : FominKirillovAlgebra K (m + 1)} (ha : a ∈ degSpace K (m + 1) d)
    (h0 : comulDegComp K (m + 1) 1 (d - 1) a = 0) : a = 0 := by
  let G := Equiv.Perm (Fin (m + 1))
  have hDL_zero : fkLeftDiff K (m + 1) a = 0 := by
    rwa [fkLeftDiff_eq_comulDegComp (by omega : 1 ≤ d) ha]
  set z₀ := (fpDecompEquiv K m).symm a
  have hz₀ : fpDecompEquiv K m z₀ = a := LinearEquiv.apply_symm_apply _ a
  have hcell_eq : ∀ k : ℕ, k + 1 ≤ d →
      fpBidegProj K m k (d - k) a = 0 →
      fpTerm1Map K m d (k + 1) z₀ = 0 := by
    intro k hkd hk0
    have hproj : TensorProduct.map LinearMap.id (fpBidegProj K m k (d - 1 - k))
        (fkLeftDiff K (m + 1) a) = 0 := by rw [hDL_zero, map_zero]
    rw [sum_fpBidegProj_of_mem_degSpace ha, map_sum, map_sum] at hproj
    have h_each : ∀ j ∈ Finset.range (d + 1),
        TensorProduct.map LinearMap.id (fpBidegProj K m k (d - 1 - k))
          (fkLeftDiff K (m + 1) (fpBidegProj K m j (d - j) a)) =
          if j = k + 1 then fpTerm1Map K m d (k + 1) z₀ else 0 := by
      intro j _
      rw [← hz₀, fkLeftDiff_fpBidegProj_decomp z₀, map_add, fpTerm1Map_bideg hkd z₀,
        fpTerm2Map_bideg z₀]
      have ht2_k : ∑ g ∈ (Finset.univ : Finset G), fpTerm2Map K m d k g z₀ = 0 := by
        have hz_k : TensorProduct.map (cDegProj K m k) (degProj K m (d - k)) z₀ = 0 :=
          (fpDecompEquiv K m).injective (by
            rw [map_zero, ← fpBidegProj_fpDecompEquiv, hz₀]; exact hk0)
        have hfac : ∀ g : G, fpTerm2Map K m d k g z₀ = 0 := fun g ↦ by
          have htmap : TensorProduct.map (cWtProj K m g ∘ₗ cDegProj K m k)
              (TensorProduct.map (embedSucc K m).toLinearMap LinearMap.id ∘ₗ
                fkLeftDiff K m ∘ₗ degProj K m (d - k)) =
            TensorProduct.map (cWtProj K m g)
              (TensorProduct.map (embedSucc K m).toLinearMap LinearMap.id ∘ₗ fkLeftDiff K m) ∘ₗ
              TensorProduct.map (cDegProj K m k) (degProj K m (d - k)) :=
            TensorProduct.ext' fun _ _ ↦ rfl
          simp only [fpTerm2Map, LinearMap.comp_apply, htmap, hz_k, map_zero]
        exact Finset.sum_eq_zero fun g _ ↦ hfac g
      by_cases hjk1 : j = k + 1
      · subst hjk1
        rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right hjk1, zero_add]
        by_cases hjk : j = k
        · subst hjk; rw [ite_eq_left ⟨rfl, hkd⟩, ht2_k, ite_eq_right hjk1]
        · rw [ite_eq_right (fun h ↦ hjk h.1), ite_eq_right hjk1]
    rwa [Finset.sum_congr rfl h_each, Finset.sum_ite_eq' _ (k + 1),
      ite_eq_left (Finset.mem_range.mpr (by omega))] at hproj
  have hvanish : ∀ r : ℕ, r ≤ d → fpBidegProj K m r (d - r) a = 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      have hproj0 : TensorProduct.map (projPred K m).toLinearMap
          ((projPred K m).toLinearMap ∘ₗ fpBidegProj K m 0 (d - 1))
          (fkLeftDiff K (m + 1) a) = 0 := by rw [hDL_zero, map_zero]
      rw [sum_fpBidegProj_of_mem_degSpace ha, map_sum, map_sum] at hproj0
      have h_each0 : ∀ j ∈ Finset.range (d + 1),
          TensorProduct.map (projPred K m).toLinearMap
            ((projPred K m).toLinearMap ∘ₗ fpBidegProj K m 0 (d - 1))
            (fkLeftDiff K (m + 1) (fpBidegProj K m j (d - j) a)) =
            if j = 0 then fkLeftDiff K m (projPred K m (fpBidegProj K m 0 d a)) else 0 :=
        fun j _ ↦ by rw [← hz₀]; exact projPred_fkLeftDiff_fpBidegProj_zero hd z₀
      rw [Finset.sum_congr rfl h_each0, Finset.sum_ite_eq' _ 0,
        ite_eq_left (Finset.mem_range.mpr (Nat.zero_lt_succ d))] at hproj0
      have hb0_eq :
          fpBidegProj K m 0 d a = embedSucc K m (projPred K m (fpBidegProj K m 0 d a)) := by
        rw [← hz₀, fpBidegProj_fpDecompEquiv]
        induction z₀ using TensorProduct.inductionOn with
        | tmul x b =>
          simp only [TensorProduct.map_tmul, fpDecompEquiv_tmul, cDegProj_zero_apply,
            AlgHom.commutes, ← Algebra.smul_def, map_smul, projPred_embedSucc]
        | add _ _ j₁ j₂ => simp only [map_add, ← j₁, ← j₂]
      have hb0_deg : projPred K m (fpBidegProj K m 0 d a) ∈ degSpace K m d := by
        rw [← hz₀, fpBidegProj_fpDecompEquiv]
        induction z₀ using TensorProduct.inductionOn with
        | tmul x b =>
          simp only [TensorProduct.map_tmul, fpDecompEquiv_tmul, cDegProj_zero_apply,
            AlgHom.commutes, ← Algebra.smul_def, map_smul, projPred_embedSucc]
          exact Submodule.smul_mem _ _ (degProj_mem_degSpace d b)
        | add _ _ j₁ j₂ => simp only [map_add]; exact Submodule.add_mem _ j₁ j₂
      have hb0_zero : projPred K m (fpBidegProj K m 0 d a) = 0 :=
        hB d hd le_rfl _ hb0_deg
          (by rwa [← fkLeftDiff_eq_comulDegComp (by omega : 1 ≤ d) hb0_deg])
      rw [hb0_eq, hb0_zero, map_zero]
    | succ k ih =>
      intro hrd
      have hvan_k := ih (by omega)
      have hstep_k := hcell_eq k hrd hvan_k
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.zero_add] at hstep_k ⊢
        have hmul_eq : (LinearMap.mul' K (FominKirillovAlgebra K (m + 1)))
            (fpTerm1Map K m d 1 z₀) = fpBidegProj K m 1 (d - 1) a := by
          rw [← hz₀, fpBidegProj_fpDecompEquiv]
          induction z₀ using TensorProduct.inductionOn with
          | tmul x b =>
            simp only [fpTerm1Map, TensorProduct.map_tmul, LinearMap.comp_apply,
              LinearEquiv.coe_coe, LinearMap.id_apply, cLeftDiff_cDegProj_one x,
              TensorProduct.assoc_tmul, fpDecompEquiv_tmul, map_one, one_mul,
              LinearMap.mul'_apply]
          | add _ _ j₁ j₂ => simp only [map_add, j₁, j₂]
        rw [← hmul_eq, hstep_k, map_zero]
      · have h2k1 : 2 ≤ k + 1 := by omega
        let cSub : Submodule K (CAlg K m) := LinearMap.range (cDegProj K m (k + 1))
        let φc : cSub →ₗ[K] FominKirillovAlgebra K (m + 1) ⊗[K] CAlg K m :=
          (cLeftDiff K m).comp cSub.subtype
        have hφc_inj : Function.Injective φc := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro u hu
          rw [Submodule.mem_bot]
          obtain ⟨x, hx⟩ := u.2
          have hmem_deg : cToFK K m u.1 ∈ degSpace K (m + 1) (k + 1) := by
            rw [← hx, cToFK_cDegProj]; exact degProj_mem_degSpace (k + 1) _
          have h0_fk : comulDegComp K (m + 1) 1 (k + 1 - 1) (cToFK K m u.1) = 0 := by
            rw [← fkLeftDiff_eq_comulDegComp (by omega : 1 ≤ k + 1) hmem_deg,
              ← map_cToFK_cLeftDiff]
            change TensorProduct.map LinearMap.id (cToFK K m).toLinearMap (φc u) = 0
            rw [LinearMap.mem_ker.mp hu, map_zero]
          exact Subtype.ext (cToFK_injective (by
            rw [Submodule.coe_zero, map_zero]
            exact hC (k + 1) h2k1 hrd _ (cToFK_mem_fpSubalgebra u.1) hmem_deg h0_fk))
        let pSub : CAlg K m →ₗ[K] cSub := (cDegProj K m (k + 1)).rangeRestrict
        have hsub_pSub : cSub.subtype.comp pSub = cDegProj K m (k + 1) :=
          LinearMap.ext fun _ ↦ rfl
        have hφ_pSub : φc.comp pSub = cLeftDiff K m ∘ₗ cDegProj K m (k + 1) :=
          LinearMap.ext fun _ ↦ rfl
        have hsub_zero : TensorProduct.map pSub (degProj K m (d - (k + 1))) z₀ = 0 := by
          apply tensorMap_injective_of_injective (f := φc) (g := LinearMap.id)
            hφc_inj Function.injective_id
          rw [map_zero, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hφ_pSub,
            LinearMap.id_comp]
          apply (TensorProduct.assoc K (FominKirillovAlgebra K (m + 1)) (CAlg K m)
            (FominKirillovAlgebra K m)).injective
          rw [map_zero]
          apply tensorMap_injective_of_injective (f := LinearMap.id)
            (g := (fpDecompEquiv K m).toLinearMap) Function.injective_id
            (fpDecompEquiv K m).injective
          rw [map_zero]
          exact hstep_k
        rw [← hz₀, fpBidegProj_fpDecompEquiv]
        have hfact_sub : TensorProduct.map (cSub.subtype ∘ₗ pSub)
            (degProj K m (d - (k + 1))) =
            TensorProduct.map cSub.subtype LinearMap.id ∘ₗ
              TensorProduct.map pSub (degProj K m (d - (k + 1))) :=
          TensorProduct.ext' fun _ _ ↦ rfl
        rw [← hsub_pSub, hfact_sub, LinearMap.comp_apply, hsub_zero, map_zero, map_zero]
  rw [sum_fpBidegProj_of_mem_degSpace ha]
  exact Finset.sum_eq_zero fun r hr ↦ hvanish r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))

end FieldLevel

end FPInductiveDiff

end FominKirillov

end PaperLib
