module

public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
public import PaperLib.LinearAlgebra.SemiTensorProduct.LexUnfolding
public import PaperLib.LinearAlgebra.TensorProduct.TensorTrain

/-!
# Multi-Mode Hypermatrix Contractions and Onto-Contraction STP

Ordered mode-subset complements and bipartitions, general multi-mode contracted products of
hypermatrices over arbitrary semirings, matricization factorization into ordinary matrix
multiplication, bridge to `Matrix.contractLastFirst`, and onto-contraction left semi-tensor
product theorems inside `namespace Matrix`.

## Main declarations

* `Matrix.contractRemEmb`, `Matrix.contractSplitEquiv`, `Matrix.contractSplitEquivLeft`:
  ordered mode-subset complements and canonical mode-bipartition equivalences.
* `Matrix.hyperContractDims`, `Matrix.hyperContract`: general multi-mode contracted product of
  hypermatrices over arbitrary semirings, with bi-additivity, zero annihilation, and scalar
  homogeneity.
* `Matrix.lexMatricizeEquiv_hyperContract`, `Matrix.hyperContract_last_first_eq_contractLastFirst`,
  `Matrix.lexVecEquiv_hyperContract_of_equiv`, `Matrix.ontoContractPerm`,
  `Matrix.lexRowStackEquiv_hyperContract_of_equiv_eq_semiTensor`,
  `Matrix.lexRowStackEquiv_hyperContract_refl_eq_semiTensor`: matricization factorization into
  ordinary matrix multiplication, bridge to `Matrix.contractLastFirst`, and onto-contraction left
  semi-tensor product formulas.
* `Matrix.hyperContract_example_3_1_5_witness`, `Matrix.onto_hyperContract_semiTensor_fin_two`:
  concrete `Fin 2` / `Fin 3` non-vacuity and faithfulness witnesses.
-/

@[expose] public section

namespace Matrix

open PaperLib.Matrix (kroneckerReindex kroneckerReindex_apply_finProdFinEquiv)

/-! ### 1. Ordered mode-subset complements and bipartitions -/

section ModeBipartition
variable {d r s : ℕ}

/-- Cardinality of `(Finset.univ.map α)ᶜ` for an embedding `α : Fin s ↪ Fin d`. -/
@[simp] theorem card_compl_map_fin_eq (α : Fin s ↪ Fin d) :
    ((Finset.univ.map α)ᶜ : Finset (Fin d)).card = d - s := by
  rw [Finset.card_compl, Finset.card_map, Finset.card_fin, Fintype.card_fin]

/-- Canonical strictly monotone enumeration of `(Finset.univ.map α)ᶜ` for `α : Fin s ↪ Fin d`. -/
def contractRemEmb (α : Fin s ↪ Fin d) : Fin (d - s) ↪o Fin d :=
  ((Finset.univ.map α)ᶜ).orderEmbOfFin (card_compl_map_fin_eq α)

/-- Definitional expansion of `Matrix.contractRemEmb`. -/
theorem contractRemEmb_def (α : Fin s ↪ Fin d) :
    contractRemEmb α = ((Finset.univ.map α)ᶜ).orderEmbOfFin (card_compl_map_fin_eq α) := by rfl

theorem contractRemEmb_notMem_map (α : Fin s ↪ Fin d) (i : Fin (d - s)) :
    contractRemEmb α i ∉ Finset.univ.map α :=
  Finset.mem_compl.mp (((Finset.univ.map α)ᶜ).orderEmbOfFin_mem (card_compl_map_fin_eq α) i)

@[simp] theorem contractRemEmb_ne_apply (α : Fin s ↪ Fin d) (i : Fin (d - s)) (t : Fin s) :
    contractRemEmb α i ≠ α t :=
  fun h ↦ contractRemEmb_notMem_map α i (Finset.mem_map.mpr ⟨t, Finset.mem_univ t, h.symm⟩)

@[simp] theorem apply_ne_contractRemEmb (α : Fin s ↪ Fin d) (t : Fin s) (i : Fin (d - s)) :
    α t ≠ contractRemEmb α i := (contractRemEmb_ne_apply α i t).symm

/-- Canonical mode-bipartition equivalence `Fin (d - s) ⊕ Fin s ≃ Fin d` placing `contractRemEmb α`
on the left and `α` on the right. -/
def contractSplitEquiv (α : Fin s ↪ Fin d) : Fin (d - s) ⊕ Fin s ≃ Fin d where
  toFun := Sum.elim (contractRemEmb α) α
  invFun k :=
    if hk : ∃ t : Fin s, α t = k then .inr (Fin.find (fun t ↦ α t = k) hk)
    else .inl (((Finset.univ.map α)ᶜ).orderIsoOfFin (card_compl_map_fin_eq α) |>.symm
      ⟨k, Finset.mem_compl.mpr (by simpa [Finset.mem_map] using hk)⟩)
  left_inv x := by
    rcases x with i | t
    · dsimp only [Sum.elim_inl]; split_ifs with hk
      · obtain ⟨t, ht⟩ := hk; exact False.elim (apply_ne_contractRemEmb α t i ht)
      · exact congrArg Sum.inl (((Finset.univ.map α)ᶜ).orderIsoOfFin
          (card_compl_map_fin_eq α) |>.symm_apply_eq.mpr (Subtype.ext rfl))
    · dsimp only [Sum.elim_inr]; split_ifs with hk
      · exact congrArg Sum.inr (α.injective (Fin.find_spec hk))
      · exact False.elim (hk ⟨t, rfl⟩)
  right_inv k := by
    dsimp only; split_ifs with hk
    · exact Fin.find_spec hk
    · dsimp only [Sum.elim_inl]
      have hmem : k ∈ (Finset.univ.map α)ᶜ :=
        Finset.mem_compl.mpr (by simpa [Finset.mem_map] using hk)
      change ↑(((Finset.univ.map α)ᶜ).orderIsoOfFin (card_compl_map_fin_eq α)
        (((Finset.univ.map α)ᶜ).orderIsoOfFin (card_compl_map_fin_eq α) |>.symm ⟨k, hmem⟩)) = k
      rw [OrderIso.apply_symm_apply]

/-- Definitional expansion of `Matrix.contractSplitEquiv`. -/
theorem contractSplitEquiv_def (α : Fin s ↪ Fin d) (x : Fin (d - s) ⊕ Fin s) :
    contractSplitEquiv α x = Sum.elim (contractRemEmb α) α x := by rfl

@[simp, grind =] theorem contractSplitEquiv_inl (α : Fin s ↪ Fin d) (i : Fin (d - s)) :
    contractSplitEquiv α (.inl i) = contractRemEmb α i := by rfl

@[simp, grind =] theorem contractSplitEquiv_inr (α : Fin s ↪ Fin d) (t : Fin s) :
    contractSplitEquiv α (.inr t) = α t := by rfl

@[simp, grind =] theorem contractSplitEquiv_symm_contractRemEmb (α : Fin s ↪ Fin d)
    (i : Fin (d - s)) : (contractSplitEquiv α).symm (contractRemEmb α i) = .inl i :=
  (contractSplitEquiv α).symm_apply_apply (.inl i)

@[simp, grind =] theorem contractSplitEquiv_symm_apply_emb (α : Fin s ↪ Fin d) (t : Fin s) :
    (contractSplitEquiv α).symm (α t) = .inr t :=
  (contractSplitEquiv α).symm_apply_apply (.inr t)

/-- Canonical mode-bipartition equivalence `Fin s ⊕ Fin (r - s) ≃ Fin r` placing `β` on the left
and `contractRemEmb β` on the right. -/
def contractSplitEquivLeft (β : Fin s ↪ Fin r) : Fin s ⊕ Fin (r - s) ≃ Fin r :=
  (Equiv.sumComm (Fin s) (Fin (r - s))).trans (contractSplitEquiv β)

/-- Definitional expansion of `Matrix.contractSplitEquivLeft`. -/
theorem contractSplitEquivLeft_def (β : Fin s ↪ Fin r) :
    contractSplitEquivLeft β =
      (Equiv.sumComm (Fin s) (Fin (r - s))).trans (contractSplitEquiv β) := by rfl

@[simp, grind =] theorem contractSplitEquivLeft_inl (β : Fin s ↪ Fin r) (t : Fin s) :
    contractSplitEquivLeft β (.inl t) = β t := by rfl

@[simp, grind =] theorem contractSplitEquivLeft_inr (β : Fin s ↪ Fin r) (j : Fin (r - s)) :
    contractSplitEquivLeft β (.inr j) = contractRemEmb β j := by rfl

@[simp, grind =] theorem contractSplitEquivLeft_symm_apply_emb (β : Fin s ↪ Fin r) (t : Fin s) :
    (contractSplitEquivLeft β).symm (β t) = .inl t :=
  (contractSplitEquivLeft β).symm_apply_apply (.inl t)

@[simp, grind =] theorem contractSplitEquivLeft_symm_contractRemEmb (β : Fin s ↪ Fin r)
    (j : Fin (r - s)) : (contractSplitEquivLeft β).symm (contractRemEmb β j) = .inr j :=
  (contractSplitEquivLeft β).symm_apply_apply (.inr j)

end ModeBipartition

/-! ### 2. General multi-mode contracted product `Matrix.hyperContract` -/

section HyperContract
variable {d r s : ℕ} {n : Fin d → ℕ} {m : Fin r → ℕ} {S R : Type*}

/-- Output mode-dimension profile `Fin ((d - s) + (r - s)) → ℕ` for `Matrix.hyperContract`. -/
def hyperContractDims (n : Fin d → ℕ) (m : Fin r → ℕ) (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r) :
    Fin ((d - s) + (r - s)) → ℕ :=
  Fin.append (n ∘ contractRemEmb α) (m ∘ contractRemEmb β)

/-- Definitional expansion of `Matrix.hyperContractDims`. -/
theorem hyperContractDims_def (n : Fin d → ℕ) (m : Fin r → ℕ) (α : Fin s ↪ Fin d)
    (β : Fin s ↪ Fin r) :
    hyperContractDims n m α β = Fin.append (n ∘ contractRemEmb α) (m ∘ contractRemEmb β) := by rfl

@[simp, grind =] theorem hyperContractDims_castAdd (n : Fin d → ℕ) (m : Fin r → ℕ)
    (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r) (i : Fin (d - s)) :
    hyperContractDims n m α β (Fin.castAdd (r - s) i) = n (contractRemEmb α i) :=
  Fin.append_left (n ∘ contractRemEmb α) (m ∘ contractRemEmb β) i

@[simp, grind =] theorem hyperContractDims_natAdd (n : Fin d → ℕ) (m : Fin r → ℕ)
    (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r) (j : Fin (r - s)) :
    hyperContractDims n m α β (Fin.natAdd (d - s) j) = m (contractRemEmb β j) :=
  Fin.append_right (n ∘ contractRemEmb α) (m ∘ contractRemEmb β) j

@[grind =] theorem hyperContractDims_finSumFinEquiv_inl (n : Fin d → ℕ) (m : Fin r → ℕ)
    (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r) (i : Fin (d - s)) :
    hyperContractDims n m α β (finSumFinEquiv (.inl i)) = n (contractRemEmb α i) :=
  Fin.append_left (n ∘ contractRemEmb α) (m ∘ contractRemEmb β) i

@[grind =] theorem hyperContractDims_finSumFinEquiv_inr (n : Fin d → ℕ) (m : Fin r → ℕ)
    (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r) (j : Fin (r - s)) :
    hyperContractDims n m α β (finSumFinEquiv (.inr j)) = m (contractRemEmb β j) :=
  Fin.append_right (n ∘ contractRemEmb α) (m ∘ contractRemEmb β) j

/-- Left multi-index assembly for `Matrix.hyperContract`. -/
def hyperContractLeftIdx (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r)
    (I : (u : Fin ((d - s) + (r - s))) → Fin (hyperContractDims n m α β u))
    (k : (t : Fin s) → Fin (n (α t))) : (i : Fin d) → Fin (n i) :=
  Equiv.piCongrLeft (fun i ↦ Fin (n i)) (contractSplitEquiv α)
    ((Equiv.sumPiEquivProdPi fun x ↦ Fin (n (contractSplitEquiv α x))).symm
      (fun i ↦ Fin.cast (hyperContractDims_castAdd n m α β i) (I (Fin.castAdd (r - s) i)), k))

/-- Definitional expansion of `Matrix.hyperContractLeftIdx`. -/
theorem hyperContractLeftIdx_def (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r)
    (I : (u : Fin ((d - s) + (r - s))) → Fin (hyperContractDims n m α β u))
    (k : (t : Fin s) → Fin (n (α t))) :
    hyperContractLeftIdx α β I k =
      Equiv.piCongrLeft (fun i ↦ Fin (n i)) (contractSplitEquiv α)
        ((Equiv.sumPiEquivProdPi fun x ↦ Fin (n (contractSplitEquiv α x))).symm
          (fun i ↦ Fin.cast (hyperContractDims_castAdd n m α β i)
            (I (Fin.castAdd (r - s) i)), k)) := by rfl

/-- Right multi-index assembly for `Matrix.hyperContract`. -/
def hyperContractRightIdx (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r) (hdim : ∀ t, n (α t) = m (β t))
    (I : (u : Fin ((d - s) + (r - s))) → Fin (hyperContractDims n m α β u))
    (k : (t : Fin s) → Fin (n (α t))) : (j : Fin r) → Fin (m j) :=
  Equiv.piCongrLeft (fun j ↦ Fin (m j)) (contractSplitEquivLeft β)
    ((Equiv.sumPiEquivProdPi fun y ↦ Fin (m (contractSplitEquivLeft β y))).symm
      (fun t ↦ Fin.cast (hdim t) (k t),
        fun j ↦ Fin.cast (hyperContractDims_natAdd n m α β j) (I (Fin.natAdd (d - s) j))))

/-- Definitional expansion of `Matrix.hyperContractRightIdx`. -/
theorem hyperContractRightIdx_def (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r)
    (hdim : ∀ t, n (α t) = m (β t))
    (I : (u : Fin ((d - s) + (r - s))) → Fin (hyperContractDims n m α β u))
    (k : (t : Fin s) → Fin (n (α t))) :
    hyperContractRightIdx α β hdim I k =
      Equiv.piCongrLeft (fun j ↦ Fin (m j)) (contractSplitEquivLeft β)
        ((Equiv.sumPiEquivProdPi fun y ↦ Fin (m (contractSplitEquivLeft β y))).symm
          (fun t ↦ Fin.cast (hdim t) (k t),
            fun j ↦ Fin.cast (hyperContractDims_natAdd n m α β j)
              (I (Fin.natAdd (d - s) j)))) := by rfl

@[simp, grind =] theorem hyperContractLeftIdx_contractRemEmb (α : Fin s ↪ Fin d)
    (β : Fin s ↪ Fin r) (I : (u : Fin ((d - s) + (r - s))) → Fin (hyperContractDims n m α β u))
    (k : (t : Fin s) → Fin (n (α t))) (i : Fin (d - s)) :
    hyperContractLeftIdx α β I k (contractRemEmb α i) =
      Fin.cast (hyperContractDims_castAdd n m α β i) (I (Fin.castAdd (r - s) i)) :=
  Equiv.piCongrLeft_sumInl (fun i ↦ Fin (n i)) (contractSplitEquiv α) _ _ i

@[simp, grind =] theorem hyperContractLeftIdx_apply_emb (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r)
    (I : (u : Fin ((d - s) + (r - s))) → Fin (hyperContractDims n m α β u))
    (k : (t : Fin s) → Fin (n (α t))) (t : Fin s) :
    hyperContractLeftIdx α β I k (α t) = k t :=
  Equiv.piCongrLeft_sumInr (fun i ↦ Fin (n i)) (contractSplitEquiv α) _ _ t

@[simp, grind =] theorem hyperContractRightIdx_apply_emb (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r)
    (hdim : ∀ t, n (α t) = m (β t))
    (I : (u : Fin ((d - s) + (r - s))) → Fin (hyperContractDims n m α β u))
    (k : (t : Fin s) → Fin (n (α t))) (t : Fin s) :
    hyperContractRightIdx α β hdim I k (β t) = Fin.cast (hdim t) (k t) :=
  Equiv.piCongrLeft_sumInl (fun j ↦ Fin (m j)) (contractSplitEquivLeft β) _ _ t

@[simp, grind =] theorem hyperContractRightIdx_contractRemEmb (α : Fin s ↪ Fin d)
    (β : Fin s ↪ Fin r) (hdim : ∀ t, n (α t) = m (β t))
    (I : (u : Fin ((d - s) + (r - s))) → Fin (hyperContractDims n m α β u))
    (k : (t : Fin s) → Fin (n (α t))) (j : Fin (r - s)) :
    hyperContractRightIdx α β hdim I k (contractRemEmb β j) =
      Fin.cast (hyperContractDims_natAdd n m α β j) (I (Fin.natAdd (d - s) j)) :=
  Equiv.piCongrLeft_sumInr (fun j ↦ Fin (m j)) (contractSplitEquivLeft β) _ _ j

/-- General multi-mode contracted product of hypermatrices `A` and `B` over any semiring `R`. -/
def hyperContract [Semiring R] (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r)
    (hdim : ∀ t, n (α t) = m (β t)) (A : ((i : Fin d) → Fin (n i)) → R)
    (B : ((j : Fin r) → Fin (m j)) → R) :
    ((u : Fin ((d - s) + (r - s))) → Fin (hyperContractDims n m α β u)) → R :=
  fun I ↦ ∑ k : (t : Fin s) → Fin (n (α t)),
    A (hyperContractLeftIdx α β I k) * B (hyperContractRightIdx α β hdim I k)

/-- Definitional expansion of `Matrix.hyperContract`. -/
theorem hyperContract_def [Semiring R] (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r)
    (hdim : ∀ t, n (α t) = m (β t)) (A : ((i : Fin d) → Fin (n i)) → R)
    (B : ((j : Fin r) → Fin (m j)) → R) :
    hyperContract α β hdim A B = fun I ↦ ∑ k : (t : Fin s) → Fin (n (α t)),
      A (hyperContractLeftIdx α β I k) * B (hyperContractRightIdx α β hdim I k) := by rfl

@[simp, grind =] theorem hyperContract_apply [Semiring R] (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r)
    (hdim : ∀ t, n (α t) = m (β t)) (A : ((i : Fin d) → Fin (n i)) → R)
    (B : ((j : Fin r) → Fin (m j)) → R)
    (I : (u : Fin ((d - s) + (r - s))) → Fin (hyperContractDims n m α β u)) :
    hyperContract α β hdim A B I = ∑ k : (t : Fin s) → Fin (n (α t)),
      A (hyperContractLeftIdx α β I k) * B (hyperContractRightIdx α β hdim I k) := by rfl

@[simp, grind =] theorem hyperContract_zero_left [Semiring R] (α : Fin s ↪ Fin d)
    (β : Fin s ↪ Fin r) (hdim : ∀ t, n (α t) = m (β t)) (B : ((j : Fin r) → Fin (m j)) → R) :
    hyperContract α β hdim (0 : ((i : Fin d) → Fin (n i)) → R) B = 0 := by funext _; simp

@[simp, grind =] theorem hyperContract_zero_right [Semiring R] (α : Fin s ↪ Fin d)
    (β : Fin s ↪ Fin r) (hdim : ∀ t, n (α t) = m (β t)) (A : ((i : Fin d) → Fin (n i)) → R) :
    hyperContract α β hdim A (0 : ((j : Fin r) → Fin (m j)) → R) = 0 := by funext _; simp

/-- Left additivity of `Matrix.hyperContract` over any semiring `R`. -/
theorem hyperContract_add_left [Semiring R] (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r)
    (hdim : ∀ t, n (α t) = m (β t)) (A₁ A₂ : ((i : Fin d) → Fin (n i)) → R)
    (B : ((j : Fin r) → Fin (m j)) → R) :
    hyperContract α β hdim (A₁ + A₂) B =
      hyperContract α β hdim A₁ B + hyperContract α β hdim A₂ B := by
  funext _; simp [add_mul, Finset.sum_add_distrib]

/-- Right additivity of `Matrix.hyperContract` over any semiring `R`. -/
theorem hyperContract_add_right [Semiring R] (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r)
    (hdim : ∀ t, n (α t) = m (β t)) (A : ((i : Fin d) → Fin (n i)) → R)
    (B₁ B₂ : ((j : Fin r) → Fin (m j)) → R) :
    hyperContract α β hdim A (B₁ + B₂) =
      hyperContract α β hdim A B₁ + hyperContract α β hdim A B₂ := by
  funext _; simp [mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `Matrix.hyperContract`. -/
theorem smul_hyperContract [Semiring R] [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    (c : S) (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r) (hdim : ∀ t, n (α t) = m (β t))
    (A : ((i : Fin d) → Fin (n i)) → R) (B : ((j : Fin r) → Fin (m j)) → R) :
    hyperContract α β hdim (c • A) B = c • hyperContract α β hdim A B := by
  funext _; simp [smul_mul_assoc, Finset.smul_sum]

/-- Right scalar homogeneity of `Matrix.hyperContract`. -/
theorem hyperContract_smul [Semiring R] [Monoid S] [DistribMulAction S R] [SMulCommClass S R R]
    (c : S) (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r)
    (hdim : ∀ t, n (α t) = m (β t)) (A : ((i : Fin d) → Fin (n i)) → R)
    (B : ((j : Fin r) → Fin (m j)) → R) :
    hyperContract α β hdim A (c • B) = c • hyperContract α β hdim A B := by
  funext _; simp [mul_smul_comm, Finset.smul_sum]

end HyperContract

/-! ### 3. Matricization factorization, last-first bridge, and onto-contraction STP -/

section MatricizationFactorization
variable {d r s : ℕ} {n : Fin d → ℕ} {m : Fin r → ℕ} {R : Type*}

private lemma lexMultiIndexEquiv_eq_of_val {q : ℕ} {n₁ n₂ : Fin q → ℕ} (hn : ∀ u, n₁ u = n₂ u)
    (i₁ : (u : Fin q) → Fin (n₁ u)) (i₂ : (u : Fin q) → Fin (n₂ u))
    (hi : ∀ u, (i₁ u).val = (i₂ u).val) :
    finCongr (Finset.prod_congr rfl fun u _ ↦ hn u) (lexMultiIndexEquiv n₁ i₁) =
      lexMultiIndexEquiv n₂ i₂ := by
  ext; simp only [finCongr_apply, Fin.val_cast, lexMultiIndexEquiv_val, lexStride_def]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [hi u, Finset.prod_congr rfl fun v _ ↦ hn v]

private lemma fin_dep_val_eq {ι : Type*} {ν : ι → ℕ} {a b : ι} (f : (x : ι) → Fin (ν x))
    (h : a = b) : (f a).val = (f b).val := by subst h; rfl

private lemma reindex_finCongr_comp {a a' a'' b b' b'' : ℕ} (ha1 : a = a') (ha2 : a' = a'')
    (hb1 : b = b') (hb2 : b' = b'') (M : Matrix (Fin a) (Fin b) R) :
    reindex (finCongr ha2) (finCongr hb2) (reindex (finCongr ha1) (finCongr hb1) M) =
      reindex (finCongr (ha1.trans ha2)) (finCongr (hb1.trans hb2)) M := by
  subst ha1 ha2 hb1 hb2; rfl

/-- Row-product identity for `Matrix.hyperContractDims` along `finSumFinEquiv.inl`. -/
theorem prod_hyperContractDims_inl (n : Fin d → ℕ) (m : Fin r → ℕ) (α : Fin s ↪ Fin d)
    (β : Fin s ↪ Fin r) :
    (∏ i : Fin (d - s), hyperContractDims n m α β (finSumFinEquiv (.inl i))) =
      ∏ i : Fin (d - s), n (contractSplitEquiv α (.inl i)) :=
  Finset.prod_congr rfl fun i _ ↦ hyperContractDims_finSumFinEquiv_inl n m α β i

/-- Column-product identity for `Matrix.hyperContractDims` along `finSumFinEquiv.inr`. -/
theorem prod_hyperContractDims_inr (n : Fin d → ℕ) (m : Fin r → ℕ) (α : Fin s ↪ Fin d)
    (β : Fin s ↪ Fin r) :
    (∏ j : Fin (r - s), hyperContractDims n m α β (finSumFinEquiv (.inr j))) =
      ∏ j : Fin (r - s), m (contractSplitEquivLeft β (.inr j)) :=
  Finset.prod_congr rfl fun j _ ↦ hyperContractDims_finSumFinEquiv_inr n m α β j

/-- Inner contracted-dimension product equality `∏ t, m (β t) = ∏ t, n (α t)`. -/
theorem prod_contractSplitEquivLeft_inl {α : Fin s ↪ Fin d} {β : Fin s ↪ Fin r}
    (hdim : ∀ t, n (α t) = m (β t)) :
    (∏ t : Fin s, m (contractSplitEquivLeft β (.inl t))) =
      ∏ t : Fin s, n (contractSplitEquiv α (.inr t)) :=
  Finset.prod_congr rfl fun t _ ↦ (hdim t).symm

/-- **Main Matricization Factorization Theorem**: over any semiring `R`, the bipartition
matricization of `Matrix.hyperContract α β hdim A B` along `finSumFinEquiv` equals the ordinary
matrix product of `lexMatricizeEquiv n (contractSplitEquiv α) R A` and
`lexMatricizeEquiv m (contractSplitEquivLeft β) R B` (up to canonical `finCongr` casts). -/
theorem lexMatricizeEquiv_hyperContract [Semiring R] (α : Fin s ↪ Fin d) (β : Fin s ↪ Fin r)
    (hdim : ∀ t, n (α t) = m (β t)) (A : ((i : Fin d) → Fin (n i)) → R)
    (B : ((j : Fin r) → Fin (m j)) → R) :
    reindex (finCongr (prod_hyperContractDims_inl n m α β))
      (finCongr (prod_hyperContractDims_inr n m α β))
      (lexMatricizeEquiv (hyperContractDims n m α β) finSumFinEquiv R
        (hyperContract α β hdim A B)) =
      lexMatricizeEquiv n (contractSplitEquiv α) R A *
        reindex (finCongr (prod_contractSplitEquivLeft_inl hdim)) (finCongr rfl)
          (lexMatricizeEquiv m (contractSplitEquivLeft β) R B) := by
  ext row col
  obtain ⟨iL, rfl⟩ :=
    (lexMultiIndexEquiv (fun i ↦ n (contractSplitEquiv α (.inl i)))).surjective row
  obtain ⟨jR, rfl⟩ :=
    (lexMultiIndexEquiv (fun j ↦ m (contractSplitEquivLeft β (.inr j)))).surjective col
  let I : (u : Fin ((d - s) + (r - s))) → Fin (hyperContractDims n m α β u) := fun u ↦
    match h : finSumFinEquiv.symm u with
    | .inl i => Fin.cast (by
        have hu : finSumFinEquiv (.inl i) = u :=
          finSumFinEquiv.apply_symm_apply u ▸ congrArg _ h.symm
        rw [← hu, hyperContractDims_finSumFinEquiv_inl]; rfl) (iL i)
    | .inr j => Fin.cast (by
        have hu : finSumFinEquiv (.inr j) = u :=
          finSumFinEquiv.apply_symm_apply u ▸ congrArg _ h.symm
        rw [← hu, hyperContractDims_finSumFinEquiv_inr]; rfl) (jR j)
  have hI_inl : ∀ i : Fin (d - s), (I (finSumFinEquiv (.inl i))).val = (iL i).val := fun i ↦ by
    dsimp only [I]; split
    · rename_i i' hi'
      have heq : i = i' := Sum.inl.inj ((finSumFinEquiv.symm_apply_apply (.inl i)).symm.trans hi')
      subst heq; apply Fin.val_cast
    · rename_i j' hj'
      exact absurd ((finSumFinEquiv.symm_apply_apply (.inl i)).symm.trans hj') (by simp)
  have hI_inr : ∀ j : Fin (r - s), (I (finSumFinEquiv (.inr j))).val = (jR j).val := fun j ↦ by
    dsimp only [I]; split
    · rename_i i' hi'
      exact absurd ((finSumFinEquiv.symm_apply_apply (.inr j)).symm.trans hi') (by simp)
    · rename_i j' hj'
      have heq : j = j' := Sum.inr.inj ((finSumFinEquiv.symm_apply_apply (.inr j)).symm.trans hj')
      subst heq; apply Fin.val_cast
  have hrow : (finCongr (prod_hyperContractDims_inl n m α β)).symm
      (lexMultiIndexEquiv (fun i ↦ n (contractSplitEquiv α (.inl i))) iL) =
      lexMultiIndexEquiv _ (fun i ↦ I (finSumFinEquiv (.inl i))) := by
    rw [Equiv.symm_apply_eq]
    exact (lexMultiIndexEquiv_eq_of_val (fun i ↦ hyperContractDims_finSumFinEquiv_inl n m α β i)
      (fun i ↦ I (finSumFinEquiv (.inl i))) iL hI_inl).symm
  have hcol : (finCongr (prod_hyperContractDims_inr n m α β)).symm
      (lexMultiIndexEquiv (fun j ↦ m (contractSplitEquivLeft β (.inr j))) jR) =
      lexMultiIndexEquiv _ (fun j ↦ I (finSumFinEquiv (.inr j))) := by
    rw [Equiv.symm_apply_eq]
    exact (lexMultiIndexEquiv_eq_of_val (fun j ↦ hyperContractDims_finSumFinEquiv_inr n m α β j)
      (fun j ↦ I (finSumFinEquiv (.inr j))) jR hI_inr).symm
  rw [reindex_apply, submatrix_apply, hrow, hcol,
    lexMatricizeEquiv_apply_split (hyperContractDims n m α β) finSumFinEquiv _ I,
    hyperContract_apply, Matrix.mul_apply,
    ← (lexMultiIndexEquiv (fun t ↦ n (contractSplitEquiv α (.inr t)))).sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hL1 : (fun i ↦ hyperContractLeftIdx α β I k (contractSplitEquiv α (.inl i))) = iL := by
    funext i; apply Fin.ext
    change (hyperContractLeftIdx α β I k (contractRemEmb α i)).val = (iL i).val
    rw [hyperContractLeftIdx_contractRemEmb, Fin.val_cast]; exact hI_inl i
  have hL2 : (fun t ↦ hyperContractLeftIdx α β I k (contractSplitEquiv α (.inr t))) = k :=
    funext fun t ↦ hyperContractLeftIdx_apply_emb α β I k t
  have hR1 : (finCongr (prod_contractSplitEquivLeft_inl hdim)).symm
      (lexMultiIndexEquiv (fun t ↦ n (contractSplitEquiv α (.inr t))) k) =
      lexMultiIndexEquiv (fun t ↦ m (contractSplitEquivLeft β (.inl t)))
        (fun t ↦ hyperContractRightIdx α β hdim I k (contractSplitEquivLeft β (.inl t))) := by
    rw [Equiv.symm_apply_eq]
    refine (lexMultiIndexEquiv_eq_of_val (fun t ↦ (hdim t).symm) _ k fun t ↦ ?_).symm
    change (hyperContractRightIdx α β hdim I k (β t)).val = (k t).val
    rw [hyperContractRightIdx_apply_emb, Fin.val_cast]
  have hR2 : (fun j ↦ hyperContractRightIdx α β hdim I k (contractSplitEquivLeft β (.inr j))) =
      jR := by
    funext j; apply Fin.ext
    change (hyperContractRightIdx α β hdim I k (contractRemEmb β j)).val = (jR j).val
    rw [hyperContractRightIdx_contractRemEmb, Fin.val_cast]; exact hI_inr j
  have hA := lexMatricizeEquiv_apply_split n (contractSplitEquiv α) A
    (hyperContractLeftIdx α β I k)
  rw [hL1, hL2] at hA
  have hB := lexMatricizeEquiv_apply_split m (contractSplitEquivLeft β) B
    (hyperContractRightIdx α β hdim I k)
  rw [hR2] at hB
  simp only [reindex_apply, submatrix_apply, finCongr_refl, Equiv.refl_symm, Equiv.coe_refl, id_eq,
    hR1, hA, hB]

end MatricizationFactorization

section LastFirstAndOnto
variable {d d₁ d₂ r : ℕ} {R : Type*}

/-- Singleton mode embedding `Fin 1 ↪ Fin q` selecting a single mode `a : Fin q`. -/
def singleModeEmb {q : ℕ} (a : Fin q) : Fin 1 ↪ Fin q where
  toFun _ := a
  inj' u v _ := Subsingleton.elim u v

@[simp, grind =] theorem singleModeEmb_apply {q : ℕ} (a : Fin q) (t : Fin 1) :
    singleModeEmb a t = a := by rfl

/-- Complement of a singleton mode `a : Fin (q + 1)` coincides with `a.succAbove` up to
`(q + 1) - 1 = q`. -/
theorem contractRemEmb_singleModeEmb {q : ℕ} (a : Fin (q + 1)) (i : Fin ((q + 1) - 1)) :
    contractRemEmb (singleModeEmb a) i = a.succAbove (Fin.cast (Nat.add_sub_cancel q 1) i) := by
  let f : Fin ((q + 1) - 1) → Fin (q + 1) :=
    fun j ↦ a.succAbove (Fin.cast (Nat.add_sub_cancel q 1) j)
  have hf_mem : ∀ j, f j ∈ (Finset.univ.map (singleModeEmb a))ᶜ := fun j ↦ by
    rw [Finset.mem_compl, Finset.mem_map]; push Not; intro _ _; exact (Fin.succAbove_ne a _).symm
  have hf_mono : StrictMono f := fun _ _ hj ↦ Fin.succAbove_lt_succAbove_iff.mpr hj
  exact congrFun
    (Finset.orderEmbOfFin_unique (card_compl_map_fin_eq (singleModeEmb a)) hf_mem hf_mono).symm i

/-- Mode-dimension equality between `hyperContractDims` for singleton last-first modes and the
`Fin.append` profile of `Matrix.contractLastFirst`. -/
theorem hyperContractDims_last_first_eq {n₁ : Fin (d₁ + 1) → ℕ} {n₂ : Fin (d₂ + 1) → ℕ}
    (u : Fin (((d₁ + 1) - 1) + ((d₂ + 1) - 1))) :
    hyperContractDims n₁ n₂ (singleModeEmb (Fin.last d₁)) (singleModeEmb (0 : Fin (d₂ + 1))) u =
      Fin.append (n₁ ∘ (Fin.last d₁).succAbove) (n₂ ∘ (0 : Fin (d₂ + 1)).succAbove)
        (Fin.cast (by omega) u) := by
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective u
  rcases x with i | j
  · have hcast : Fin.cast (by omega : ((d₁ + 1) - 1) + ((d₂ + 1) - 1) = d₁ + d₂)
        (finSumFinEquiv (.inl i)) = Fin.castAdd d₂ (Fin.cast (Nat.add_sub_cancel d₁ 1) i) := by
      ext; simp
    rw [hyperContractDims_finSumFinEquiv_inl, hcast, Fin.append_left, Function.comp_apply,
      contractRemEmb_singleModeEmb]
  · have hcast : Fin.cast (by omega : ((d₁ + 1) - 1) + ((d₂ + 1) - 1) = d₁ + d₂)
        (finSumFinEquiv (.inr j)) = Fin.natAdd d₁ (Fin.cast (Nat.add_sub_cancel d₂ 1) j) := by
      ext; simp
    rw [hyperContractDims_finSumFinEquiv_inr, hcast, Fin.append_right, Function.comp_apply,
      contractRemEmb_singleModeEmb]

/-- **Bridge to `Matrix.contractLastFirst`**: when `s = 1`, `α 0 = Fin.last d₁`, and `β 0 = 0`,
`Matrix.hyperContract` coincides with `Matrix.contractLastFirst` up to the index-order cast
`((d₁ + 1) - 1) + ((d₂ + 1) - 1) = d₁ + d₂`. -/
theorem hyperContract_last_first_eq_contractLastFirst {n₁ : Fin (d₁ + 1) → ℕ}
    {n₂ : Fin (d₂ + 1) → ℕ} [Semiring R] (hab : n₁ (Fin.last d₁) = n₂ 0)
    (𝒜 : ((i : Fin (d₁ + 1)) → Fin (n₁ i)) → R) (ℬ : ((j : Fin (d₂ + 1)) → Fin (n₂ j)) → R)
    (I : (k : Fin (d₁ + d₂)) →
      Fin (Fin.append (n₁ ∘ (Fin.last d₁).succAbove) (n₂ ∘ (0 : Fin (d₂ + 1)).succAbove) k)) :
    hyperContract (singleModeEmb (Fin.last d₁)) (singleModeEmb (0 : Fin (d₂ + 1)))
      (fun t ↦ by simpa only [singleModeEmb_apply] using hab) 𝒜 ℬ
      (fun u ↦ Fin.cast (hyperContractDims_last_first_eq u).symm (I (Fin.cast (by omega) u))) =
      contractLastFirst hab 𝒜 ℬ I := by
  have hdim1 : ∀ t : Fin 1,
      n₁ (singleModeEmb (Fin.last d₁) t) = n₂ (singleModeEmb (0 : Fin (d₂ + 1)) t) :=
    fun t ↦ by simpa only [singleModeEmb_apply] using hab
  rw [hyperContract_apply, contractLastFirst_def, tensorContract_apply]
  let e : ((t : Fin 1) → Fin (n₁ (singleModeEmb (Fin.last d₁) t))) ≃ Fin (n₁ (Fin.last d₁)) :=
    { toFun k := Fin.cast (congrArg n₁ (singleModeEmb_apply (Fin.last d₁) 0)) (k 0)
      invFun z t := Fin.cast (congrArg n₁ (singleModeEmb_apply (Fin.last d₁) t).symm) z
      left_inv k := funext fun t ↦ by rcases Subsingleton.elim 0 t with rfl; ext; simp
      right_inv _ := by ext; simp }
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  congr 1
  · congr 1; funext p
    refine (Fin.last d₁).succAboveCases ?_ (fun i ↦ ?_) p
    · rw [Fin.insertNth_apply_same]; apply Fin.ext
      calc (hyperContractLeftIdx (singleModeEmb (Fin.last d₁))
              (singleModeEmb (0 : Fin (d₂ + 1))) _ k (Fin.last d₁)).val
          = (hyperContractLeftIdx (singleModeEmb (Fin.last d₁))
              (singleModeEmb (0 : Fin (d₂ + 1))) _ k (singleModeEmb (Fin.last d₁) 0)).val :=
            fin_dep_val_eq _ (singleModeEmb_apply _ 0).symm
        _ = (e k).val := by rw [hyperContractLeftIdx_apply_emb]; simp [e]
    · rw [Fin.insertNth_apply_succAbove]
      let i' : Fin ((d₁ + 1) - 1) := Fin.cast (Nat.add_sub_cancel d₁ 1).symm i
      have hp : (Fin.last d₁).succAbove i = contractRemEmb (singleModeEmb (Fin.last d₁)) i' := by
        rw [contractRemEmb_singleModeEmb]; simp [i']
      apply Fin.ext; rw [Fin.val_cast]
      exact (fin_dep_val_eq _ hp).trans <| by
        rw [hyperContractLeftIdx_contractRemEmb, Fin.val_cast, Fin.val_cast]
        exact fin_dep_val_eq I (Fin.ext (by simp [i']))
  · congr 1; funext q
    refine (0 : Fin (d₂ + 1)).succAboveCases ?_ (fun j ↦ ?_) q
    · rw [Fin.insertNth_apply_same]; apply Fin.ext
      calc (hyperContractRightIdx (singleModeEmb (Fin.last d₁))
              (singleModeEmb (0 : Fin (d₂ + 1))) hdim1 _ k 0).val
          = (hyperContractRightIdx (singleModeEmb (Fin.last d₁))
              (singleModeEmb (0 : Fin (d₂ + 1))) hdim1 _ k
              (singleModeEmb (0 : Fin (d₂ + 1)) 0)).val :=
            fin_dep_val_eq _ (singleModeEmb_apply _ 0).symm
        _ = (Fin.cast hab (e k)).val := by rw [hyperContractRightIdx_apply_emb]; simp [e]
    · rw [Fin.insertNth_apply_succAbove]
      let j' : Fin ((d₂ + 1) - 1) := Fin.cast (Nat.add_sub_cancel d₂ 1).symm j
      have hq : (0 : Fin (d₂ + 1)).succAbove j =
          contractRemEmb (singleModeEmb (0 : Fin (d₂ + 1))) j' := by
        rw [contractRemEmb_singleModeEmb]; simp [j']
      apply Fin.ext; rw [Fin.val_cast]
      exact (fin_dep_val_eq _ hq).trans <| by
        rw [hyperContractRightIdx_contractRemEmb, Fin.val_cast, Fin.val_cast]
        exact fin_dep_val_eq I (Fin.ext (by simp [j']))

/-- Dimension product identity for an onto contraction (`s = r`, `β : Fin r ≃ Fin r`). -/
theorem prod_hyperContractDims_of_equiv {n : Fin d → ℕ} {m : Fin r → ℕ} (α : Fin r ↪ Fin d)
    (β : Fin r ≃ Fin r) :
    (∏ u : Fin ((d - r) + (r - r)), hyperContractDims n m α β.toEmbedding u) =
      ∏ i : Fin (d - r), n (contractSplitEquiv α (.inl i)) := by
  rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
  have hR : (∏ j : Fin (r - r),
      hyperContractDims n m α β.toEmbedding (finSumFinEquiv (.inr j))) = 1 := by
    have : IsEmpty (Fin (r - r)) := by rw [Nat.sub_self]; infer_instance
    exact Finset.prod_eq_one fun j _ ↦ isEmptyElim j
  rw [hR, mul_one]
  exact Finset.prod_congr rfl fun i _ ↦ hyperContractDims_finSumFinEquiv_inl n m α β.toEmbedding i

/-- Contracted-dimension product identity for `permuteModes R β B` along `β : Fin r ≃ Fin r`. -/
theorem prod_permuteModes_of_equiv {n : Fin d → ℕ} {m : Fin r → ℕ} {α : Fin r ↪ Fin d}
    {β : Fin r ≃ Fin r} (hdim : ∀ t, n (α t) = m (β t)) :
    (∏ t : Fin r, m (β t)) = ∏ t : Fin r, n (contractSplitEquiv α (.inr t)) :=
  Finset.prod_congr rfl fun t _ ↦ (hdim t).symm

/-- **Onto Contracted Product Vectorization Theorem**: when `s = r` and `β : Fin r ≃ Fin r`, over
any semiring `R`, `V_C = M_A^{\mathrm{rem}(\alpha) \times \alpha} *ᵥ V_{\beta^* B}` (up to
casts). -/
theorem lexVecEquiv_hyperContract_of_equiv {n : Fin d → ℕ} {m : Fin r → ℕ} [Semiring R]
    (α : Fin r ↪ Fin d) (β : Fin r ≃ Fin r) (hdim : ∀ t, n (α t) = m (β t))
    (A : ((i : Fin d) → Fin (n i)) → R) (B : ((j : Fin r) → Fin (m j)) → R) :
    lexVecEquiv (hyperContractDims n m α β.toEmbedding) R
      (hyperContract α β.toEmbedding hdim A B) ∘
        (finCongr (prod_hyperContractDims_of_equiv α β)).symm =
      lexMatricizeEquiv n (contractSplitEquiv α) R A *ᵥ
        (lexVecEquiv (fun t ↦ m (β t)) R (permuteModes R β B) ∘
          (finCongr (prod_permuteModes_of_equiv hdim)).symm) := by
  have hfact := lexMatricizeEquiv_hyperContract α β.toEmbedding hdim A B
  have hcol1 : (∏ j : Fin (r - r), m (contractSplitEquivLeft β.toEmbedding (.inr j))) = 1 := by
    have : IsEmpty (Fin (r - r)) := by rw [Nat.sub_self]; infer_instance
    exact Finset.prod_eq_one fun j _ ↦ isEmptyElim j
  funext row
  obtain ⟨iL, rfl⟩ :=
    (lexMultiIndexEquiv (fun i ↦ n (contractSplitEquiv α (.inl i)))).surjective row
  let col0 : Fin (∏ j : Fin (r - r), m (contractSplitEquivLeft β.toEmbedding (.inr j))) :=
    hcol1 ▸ 0
  have heq := congrFun (congrFun hfact (lexMultiIndexEquiv _ iL)) col0
  have hLHS : reindex (finCongr (prod_hyperContractDims_inl n m α β.toEmbedding))
      (finCongr (prod_hyperContractDims_inr n m α β.toEmbedding))
      (lexMatricizeEquiv (hyperContractDims n m α β.toEmbedding) finSumFinEquiv R
        (hyperContract α β.toEmbedding hdim A B)) (lexMultiIndexEquiv _ iL) col0 =
      lexVecEquiv (hyperContractDims n m α β.toEmbedding) R
        (hyperContract α β.toEmbedding hdim A B)
        ((finCongr (prod_hyperContractDims_of_equiv α β)).symm (lexMultiIndexEquiv _ iL)) := by
    obtain ⟨I, hI⟩ := (lexMultiIndexEquiv (hyperContractDims n m α β.toEmbedding)).surjective
      ((finCongr (prod_hyperContractDims_of_equiv α β)).symm (lexMultiIndexEquiv _ iL))
    have hI_eq : finCongr (prod_hyperContractDims_of_equiv α β) (lexMultiIndexEquiv _ I) =
        lexMultiIndexEquiv _ iL := (Equiv.eq_symm_apply _).mp hI
    have hval : (lexMultiIndexEquiv _ I).val =
        (lexMultiIndexEquiv
          (fun i ↦ hyperContractDims n m α β.toEmbedding (finSumFinEquiv (.inl i)))
          (fun i ↦ I (finSumFinEquiv (.inl i)))).val := by
      rw [lexMultiIndexEquiv_val, lexMultiIndexEquiv_val, ← finSumFinEquiv.sum_comp,
        Fintype.sum_sum_type]
      have : IsEmpty (Fin (r - r)) := by rw [Nat.sub_self]; infer_instance
      rw [Finset.sum_eq_zero fun x : Fin (r - r) ↦ fun _ ↦ isEmptyElim x, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg ((I _).val * ·) ?_
      rw [lexStride_def, lexStride_def, Finset.prod_filter, Finset.prod_filter,
        ← finSumFinEquiv.prod_comp, Fintype.prod_sum_type,
        Finset.prod_eq_one fun x : Fin (r - r) ↦ fun _ ↦ isEmptyElim x, mul_one]
      exact Finset.prod_congr rfl fun i' _ ↦ by
        by_cases hi : i < i' <;> simp [hi, Fin.lt_def]
    have hrow_eq : (finCongr (prod_hyperContractDims_inl n m α β.toEmbedding)).symm
        (lexMultiIndexEquiv _ iL) =
        lexMultiIndexEquiv _ (fun i ↦ I (finSumFinEquiv (.inl i))) := by
      ext; simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
      simpa [hval] using (congrArg Fin.val hI_eq).symm
    have hcol_eq : (finCongr (prod_hyperContractDims_inr n m α β.toEmbedding)).symm col0 =
        lexMultiIndexEquiv _ (fun j ↦ I (finSumFinEquiv (.inr j))) := by
      have hsub := (prod_hyperContractDims_inr n m α β.toEmbedding).trans hcol1
      ext; have := ((finCongr (prod_hyperContractDims_inr n m α β.toEmbedding)).symm col0).isLt
      have := (lexMultiIndexEquiv _ (fun j ↦ I (finSumFinEquiv (.inr j)))).isLt; omega
    rw [← hI, lexVecEquiv_lexMultiIndexEquiv, reindex_apply, submatrix_apply, hrow_eq, hcol_eq,
      lexMatricizeEquiv_apply_split]
  dsimp only [Function.comp_apply]
  rw [← hLHS, heq, Matrix.mul_apply]; dsimp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ congrArg (_ * ·) ?_
  obtain ⟨kβ, hkβ⟩ :=
    (lexMultiIndexEquiv (fun t ↦ m (β t))).surjective
      ((finCongr (prod_permuteModes_of_equiv hdim)).symm c)
  let k : (t : Fin r) → Fin (m (contractSplitEquivLeft β.toEmbedding (.inl t))) :=
    fun t ↦ Fin.cast (congrArg m (contractSplitEquivLeft_inl β.toEmbedding t).symm) (kβ t)
  have hk_val : (lexMultiIndexEquiv _ k).val = (lexMultiIndexEquiv _ kβ).val :=
    congrArg Fin.val (lexMultiIndexEquiv_eq_of_val (fun _ ↦ rfl) k kβ fun _ ↦ rfl)
  have hk0 : lexMultiIndexEquiv _ k = (finCongr (prod_contractSplitEquivLeft_inl hdim)).symm c := by
    apply (finCongr (prod_contractSplitEquivLeft_inl hdim)).injective
    rw [Equiv.apply_symm_apply]
    have hc_eq : c = finCongr (prod_permuteModes_of_equiv hdim) (lexMultiIndexEquiv _ kβ) :=
      ((Equiv.eq_symm_apply _).mp hkβ).symm
    exact Fin.ext (by simp [hk_val, hc_eq])
  let idxB : (j : Fin r) → Fin (m j) :=
    Equiv.piCongrLeft (fun j ↦ Fin (m j)) (contractSplitEquivLeft β.toEmbedding)
      ((Equiv.sumPiEquivProdPi fun y ↦ Fin (m (contractSplitEquivLeft β.toEmbedding y))).symm
        (k, fun j ↦ isEmptyElim (Fin.cast (Nat.sub_self r) j)))
  have hB1 : (fun t ↦ idxB (contractSplitEquivLeft β.toEmbedding (.inl t))) = k :=
    funext fun t ↦ Equiv.piCongrLeft_sumInl (fun j ↦ Fin (m j))
      (contractSplitEquivLeft β.toEmbedding) _ _ t
  have hBcol : col0 =
      lexMultiIndexEquiv _ (fun j ↦ idxB (contractSplitEquivLeft β.toEmbedding (.inr j))) := by
    ext; have := col0.isLt
    have := (lexMultiIndexEquiv _
      (fun j ↦ idxB (contractSplitEquivLeft β.toEmbedding (.inr j)))).isLt; omega
  have hBmat := lexMatricizeEquiv_apply_split m (contractSplitEquivLeft β.toEmbedding) B idxB
  rw [hB1, ← hBcol] at hBmat
  have hperm : permuteModes R β B kβ = B idxB := by
    rw [permuteModes_apply]; congr 1; funext j
    obtain ⟨t, rfl⟩ := β.surjective j
    rw [Equiv.piCongrLeft_apply_apply]
    have hidx : idxB (β t) = Fin.cast (congrArg m (contractSplitEquivLeft_inl β.toEmbedding t).symm)
        (kβ t) := by
      apply Fin.ext
      exact (fin_dep_val_eq idxB (contractSplitEquivLeft_inl β.toEmbedding t).symm).trans
        ((congrArg Fin.val (congrFun hB1 t)).trans (Fin.val_cast _ (kβ t)))
    exact hidx.symm
  simp only [reindex_apply, submatrix_apply, finCongr_refl, Equiv.refl_symm, Equiv.coe_refl, id_eq]
  change (lexMatricizeEquiv m (contractSplitEquivLeft β.toEmbedding) R B : Matrix _ _ R)
      ((finCongr (prod_contractSplitEquivLeft_inl hdim)).symm c) col0 =
    lexVecEquiv (fun t ↦ m (β t)) R (permuteModes R β B)
      ((finCongr (prod_permuteModes_of_equiv hdim)).symm c)
  rw [← hk0, hBmat, ← hkβ, lexVecEquiv_lexMultiIndexEquiv, hperm]

/-- Mode permutation `τ ∈ Equiv.Perm (Fin d)` ordering `(α, contractRemEmb α)`. -/
def ontoContractPerm (α : Fin r ↪ Fin d) : Equiv.Perm (Fin d) :=
  let hr : r ≤ d := by simpa using Fintype.card_le_of_injective α α.injective
  (finCongr (Nat.add_sub_of_le hr)).symm.trans
    (finSumFinEquiv.symm.trans (contractSplitEquivLeft α))

/-- Definitional expansion of `Matrix.ontoContractPerm`. -/
theorem ontoContractPerm_def (α : Fin r ↪ Fin d) :
    ontoContractPerm α = ((finCongr (Nat.add_sub_of_le
      (by simpa using Fintype.card_le_of_injective α α.injective))).symm.trans
      (finSumFinEquiv.symm.trans (contractSplitEquivLeft α))) := by rfl

@[simp, grind =] theorem ontoContractPerm_castAdd (α : Fin r ↪ Fin d) (t : Fin r) :
    ontoContractPerm α (Fin.cast (Nat.add_sub_of_le
      (by simpa using Fintype.card_le_of_injective α α.injective)) (Fin.castAdd (d - r) t)) = α t :=
  by simp [ontoContractPerm]

@[simp, grind =] theorem ontoContractPerm_natAdd (α : Fin r ↪ Fin d) (i : Fin (d - r)) :
    ontoContractPerm α (Fin.cast (Nat.add_sub_of_le
      (by simpa using Fintype.card_le_of_injective α α.injective)) (Fin.natAdd r i)) =
      contractRemEmb α i := by simp [ontoContractPerm]

/-- Product factorization
`(∏ t, n (α t)) * (∏ i, n (contractRemEmb α i)) = ∏ s, n (ontoContractPerm α s)`. -/
theorem prod_ontoContractPerm_eq (n : Fin d → ℕ) (α : Fin r ↪ Fin d) :
    (∏ t : Fin r, n (α t)) * (∏ i : Fin (d - r), n (contractRemEmb α i)) =
      ∏ s : Fin d, n (ontoContractPerm α s) := by
  let hr : r ≤ d := by simpa using Fintype.card_le_of_injective α α.injective
  let e : Fin r ⊕ Fin (d - r) ≃ Fin d := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  rw [← e.prod_comp (fun s ↦ n (ontoContractPerm α s)), Fintype.prod_sum_type]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ by simp [e, ontoContractPerm])
    (Finset.prod_congr rfl fun _ _ ↦ by simp [e, ontoContractPerm])

private lemma prod_onto_contracted_eq {n : Fin d → ℕ} {m : Fin r → ℕ} {α : Fin r ↪ Fin d}
    {β : Fin r ≃ Fin r} (hdim : ∀ t, n (α t) = m (β t)) :
    (∏ t : Fin r, m (β t)) = ∏ t : Fin r, n (α t) :=
  Finset.prod_congr rfl fun t _ ↦ (hdim t).symm

/-- Row-dimension equality for the onto-contraction semi-tensor product identity. -/
theorem onto_semiTensor_row_eq {n : Fin d → ℕ} {m : Fin r → ℕ} {α : Fin r ↪ Fin d}
    {β : Fin r ≃ Fin r} (hdim : ∀ t, n (α t) = m (β t)) (hn : ∀ s, n s ≠ 0) :
    1 * (Nat.lcm (∏ s : Fin d, n (ontoContractPerm α s)) (∏ t : Fin r, m (β t)) /
      (∏ s : Fin d, n (ontoContractPerm α s))) = 1 := by
  have hdvd : (∏ t : Fin r, m (β t)) ∣ ∏ s : Fin d, n (ontoContractPerm α s) := by
    rw [prod_onto_contracted_eq hdim, ← prod_ontoContractPerm_eq n α]; exact dvd_mul_right _ _
  rw [Nat.lcm_eq_left hdvd,
    Nat.div_self (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun s _ ↦ hn _)), mul_one]

/-- Column-dimension equality for the onto-contraction semi-tensor product identity. -/
theorem onto_semiTensor_col_eq {n : Fin d → ℕ} {m : Fin r → ℕ} {α : Fin r ↪ Fin d}
    {β : Fin r ≃ Fin r} (hdim : ∀ t, n (α t) = m (β t)) (hn : ∀ s, n s ≠ 0) :
    1 * (Nat.lcm (∏ s : Fin d, n (ontoContractPerm α s)) (∏ t : Fin r, m (β t)) /
      (∏ t : Fin r, m (β t))) =
      ∏ u : Fin ((d - r) + (r - r)), hyperContractDims n m α β.toEmbedding u := by
  have hdvd : (∏ t : Fin r, m (β t)) ∣ ∏ s : Fin d, n (ontoContractPerm α s) := by
    rw [prod_onto_contracted_eq hdim, ← prod_ontoContractPerm_eq n α]; exact dvd_mul_right _ _
  have hpos : 0 < ∏ t : Fin r, n (α t) :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hn _)
  rw [one_mul, Nat.lcm_eq_left hdvd, prod_onto_contracted_eq hdim, ← prod_ontoContractPerm_eq n α,
    Nat.mul_div_cancel_left _ hpos, prod_hyperContractDims_of_equiv α β]
  exact Finset.prod_congr rfl fun _ _ ↦ rfl

private lemma lexMultiIndexEquiv_finSumFinEquiv {a b : ℕ} (ν : Fin (a + b) → ℕ)
    (idx : (u : Fin (a + b)) → Fin (ν u)) :
    (lexMultiIndexEquiv ν idx).val =
      (finProdFinEquiv
        (lexMultiIndexEquiv (fun t : Fin a ↦ ν (finSumFinEquiv (.inl t)))
          (fun t ↦ idx (finSumFinEquiv (.inl t))),
         lexMultiIndexEquiv (fun i : Fin b ↦ ν (finSumFinEquiv (.inr i)))
          (fun i ↦ idx (finSumFinEquiv (.inr i))))).val := by
  simp only [lexMultiIndexEquiv_val, finProdFinEquiv_apply_val]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, add_comm, mul_comm (∏ i, _), Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ congrArg ((idx _).val * ·) ?_
    rw [lexStride_def, lexStride_def, Finset.prod_filter, Finset.prod_filter,
      ← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
    have hL : (∏ t : Fin a,
        if finSumFinEquiv (Sum.inr i : Fin a ⊕ Fin b) < finSumFinEquiv (.inl t) then
          ν (finSumFinEquiv (.inl t))
        else 1) = 1 := Finset.prod_eq_one fun t _ ↦ by
      have hnot : ¬(finSumFinEquiv (Sum.inr i : Fin a ⊕ Fin b) < finSumFinEquiv (.inl t)) := by
        rw [Fin.lt_def]; simp; omega
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
    rw [hL, one_mul]
    exact Finset.prod_congr rfl fun i' _ ↦ by by_cases hi : i < i' <;> simp [hi]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_assoc]; congr 1
    rw [lexStride_def, lexStride_def, Finset.prod_filter, Finset.prod_filter,
      ← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun t' _ ↦ ?_)
      (Finset.prod_congr rfl fun i _ ↦ ?_)
    · have hiff : Fin.castAdd b t < Fin.castAdd b t' ↔ t < t' := Iff.rfl
      by_cases ht : t < t'
      · simp [hiff.mpr ht, ht]
      · simp [mt hiff.mp ht, ht]
    · have hlt : finSumFinEquiv (Sum.inl t : Fin a ⊕ Fin b) < finSumFinEquiv (.inr i) := by
        rw [Fin.lt_def]; simp; omega
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)

/-- **Onto Contracted Product Semi-Tensor Theorem (general `β : Fin r ≃ Fin r`)**: over any
semiring `R`, when `∀ s, n s ≠ 0`, `lexRowStackEquiv _ R (hyperContract α β.toEmbedding hdim A B)`
equals `semiTensor (lexRowStackEquiv n R A * (kroneckerPermMatrix n (ontoContractPerm α) R)ᵀ)
  (stpColMat (lexVecEquiv _ R (permuteModes R β B)))` up to canonical `finCongr` casts. -/
theorem lexRowStackEquiv_hyperContract_of_equiv_eq_semiTensor {n : Fin d → ℕ} {m : Fin r → ℕ}
    [Semiring R] (hn : ∀ s, n s ≠ 0) (α : Fin r ↪ Fin d) (β : Fin r ≃ Fin r)
    (hdim : ∀ t, n (α t) = m (β t)) (A : ((i : Fin d) → Fin (n i)) → R)
    (B : ((j : Fin r) → Fin (m j)) → R) :
    reindex (finCongr (onto_semiTensor_row_eq hdim hn))
      (finCongr (onto_semiTensor_col_eq hdim hn))
      (semiTensor
        (lexRowStackEquiv n R A * (kroneckerPermMatrix n (ontoContractPerm α) R)ᵀ)
        (stpColMat (lexVecEquiv (fun t ↦ m (β t)) R (permuteModes R β B)))) =
      lexRowStackEquiv (hyperContractDims n m α β.toEmbedding) R
        (hyperContract α β.toEmbedding hdim A B) := by
  let τ := ontoContractPerm α
  let Pα := ∏ t : Fin r, n (α t)
  let Prem := ∏ i : Fin (d - r), n (contractRemEmb α i)
  let Pm := ∏ t : Fin r, m (β t)
  have hPτ : Pα * Prem = ∏ s : Fin d, n (τ s) := prod_ontoContractPerm_eq n α
  have hPm : Pm = Pα := prod_onto_contracted_eq hdim
  have hdvd : Pm ∣ ∏ s : Fin d, n (τ s) := by rw [hPm, ← hPτ]; exact dvd_mul_right _ _
  have hposτ : 0 < ∏ s : Fin d, n (τ s) :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun s _ ↦ hn _)
  have hposα : 0 < Pα := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun t _ ↦ hn _)
  have hdivL : Nat.lcm (∏ s : Fin d, n (τ s)) Pm / (∏ s : Fin d, n (τ s)) = 1 := by
    rw [Nat.lcm_eq_left hdvd, Nat.div_self hposτ]
  have hdivR : Nat.lcm (∏ s : Fin d, n (τ s)) Pm / Pm = Prem := by
    rw [Nat.lcm_eq_left hdvd, hPm, ← hPτ, Nat.mul_div_cancel_left _ hposα]
  let zL : Fin (Nat.lcm (∏ s : Fin d, n (τ s)) Pm / (∏ s : Fin d, n (τ s))) :=
    finCongr hdivL.symm 0
  ext row col; rw [Subsingleton.elim row 0]
  obtain ⟨iL, hiL⟩ := (lexMultiIndexEquiv (fun i ↦ n (contractSplitEquiv α (.inl i)))).surjective
    (finCongr (prod_hyperContractDims_of_equiv α β) col)
  have hcol_symm : (finCongr (prod_hyperContractDims_of_equiv α β)).symm
      (lexMultiIndexEquiv (fun i ↦ n (contractSplitEquiv α (.inl i))) iL) = col :=
    (finCongr (prod_hyperContractDims_of_equiv α β)).symm_apply_eq.mpr hiL
  have hvec := congrFun (lexVecEquiv_hyperContract_of_equiv α β hdim A B)
    (lexMultiIndexEquiv (fun i ↦ n (contractSplitEquiv α (.inl i))) iL)
  rw [Function.comp_apply] at hvec
  have hRHS : lexRowStackEquiv (hyperContractDims n m α β.toEmbedding) R
      (hyperContract α β.toEmbedding hdim A B) 0 col =
      (lexMatricizeEquiv n (contractSplitEquiv α) R A *ᵥ
        (lexVecEquiv (fun t ↦ m (β t)) R (permuteModes R β B) ∘
          (finCongr (prod_permuteModes_of_equiv hdim)).symm))
        (lexMultiIndexEquiv (fun i ↦ n (contractSplitEquiv α (.inl i))) iL) := by
    rw [lexRowStackEquiv_apply, ← hcol_symm]; exact hvec
  rw [hRHS, reindex_apply, submatrix_apply, semiTensor_def, Matrix.mul_apply]
  let eInner : Fin Pα × Fin Prem ≃
      Fin ((∏ s : Fin d, n (τ s)) *
        (Nat.lcm (∏ s : Fin d, n (τ s)) Pm / (∏ s : Fin d, n (τ s)))) :=
    finProdFinEquiv.trans (finCongr (by rw [hPτ, hdivL, mul_one]))
  rw [← eInner.sum_comp, Fintype.sum_prod_type]
  have hiL_rem : (lexMultiIndexEquiv (fun i ↦ n (contractRemEmb α i))
      (fun i ↦ Fin.cast (congrArg n (contractSplitEquiv_inl α i)) (iL i))).val =
      (lexMultiIndexEquiv (fun i ↦ n (contractSplitEquiv α (.inl i))) iL).val :=
    congrArg Fin.val (lexMultiIndexEquiv_eq_of_val (fun _ ↦ rfl) _ iL fun _ ↦ rfl)
  let urem₀ : Fin Prem :=
    lexMultiIndexEquiv (fun i ↦ n (contractRemEmb α i))
      (fun i ↦ Fin.cast (congrArg n (contractSplitEquiv_inl α i)) (iL i))
  have hcol_cast : ((finCongr (onto_semiTensor_col_eq hdim hn)).symm col) =
      finProdFinEquiv (0, finCongr hdivR.symm urem₀) := by
    ext; simp only [finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val,
      Fin.val_zero, mul_zero, add_zero]
    exact (congrArg Fin.val hiL.symm).trans hiL_rem.symm
  rw [hcol_cast]
  simp only [mulVec, dotProduct, Function.comp_apply]
  refine Finset.sum_congr rfl fun uα _ ↦ ?_
  rw [Finset.sum_eq_single urem₀]
  · obtain ⟨k, rfl⟩ := (lexMultiIndexEquiv (fun t ↦ n (α t))).surjective uα
    let k' : (t : Fin r) → Fin (n (contractSplitEquiv α (.inr t))) :=
      fun t ↦ Fin.cast (congrArg n (contractSplitEquiv_inr α t).symm) (k t)
    have hk_val : (lexMultiIndexEquiv _ k').val = (lexMultiIndexEquiv _ k).val :=
      congrArg Fin.val (lexMultiIndexEquiv_eq_of_val (fun _ ↦ rfl) k' k fun _ ↦ rfl)
    have h1L : (kroneckerReindex
        (lexRowStackEquiv n R A * (kroneckerPermMatrix n τ R)ᵀ)
        (1 : Matrix (Fin (Nat.lcm (∏ s, n (τ s)) Pm / (∏ s, n (τ s)))) _ R))
        ((finCongr (onto_semiTensor_row_eq hdim hn)).symm 0)
        (eInner (lexMultiIndexEquiv _ k, urem₀)) =
        (lexMatricizeEquiv n (contractSplitEquiv α) R A : Matrix _ _ R)
          (lexMultiIndexEquiv _ iL) (lexMultiIndexEquiv _ k') := by
      have hr0 : (finCongr (onto_semiTensor_row_eq hdim hn)).symm 0 = finProdFinEquiv (0, zL) := by
        ext; simp [zL, finProdFinEquiv_apply_val]
      have heI : eInner (lexMultiIndexEquiv _ k, urem₀) =
          finProdFinEquiv (finCongr hPτ (finProdFinEquiv (lexMultiIndexEquiv _ k, urem₀)), zL) := by
        ext; simp [eInner, zL, finProdFinEquiv_apply_val, hdivL]
      rw [hr0, heI, kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply_eq, mul_one]
      have hmulT : (lexRowStackEquiv n R A * (kroneckerPermMatrix n τ R)ᵀ) 0
          (finCongr hPτ (finProdFinEquiv (lexMultiIndexEquiv _ k, urem₀))) =
          (kroneckerPermMatrix n τ R *ᵥ lexVecEquiv n R A)
            (finCongr hPτ (finProdFinEquiv (lexMultiIndexEquiv _ k, urem₀))) := by
        simp [Matrix.mul_apply, mulVec, dotProduct]
      rw [hmulT, kroneckerPermMatrix_mulVec]
      let idxA : (s : Fin d) → Fin (n s) :=
        Equiv.piCongrLeft (fun s ↦ Fin (n s)) (contractSplitEquiv α)
          ((Equiv.sumPiEquivProdPi fun x ↦ Fin (n (contractSplitEquiv α x))).symm (iL, k'))
      have hA_split := lexMatricizeEquiv_apply_split n (contractSplitEquiv α) A idxA
      have hA_inl : (fun i ↦ idxA (contractSplitEquiv α (.inl i))) = iL :=
        funext fun i ↦ Equiv.piCongrLeft_sumInl (fun s ↦ Fin (n s)) (contractSplitEquiv α) _ _ i
      have hA_inr : (fun t ↦ idxA (contractSplitEquiv α (.inr t))) = k' :=
        funext fun t ↦ Equiv.piCongrLeft_sumInr (fun s ↦ Fin (n s)) (contractSplitEquiv α) _ _ t
      rw [hA_inl, hA_inr] at hA_split
      have hidxτ : finCongr hPτ (finProdFinEquiv (lexMultiIndexEquiv _ k, urem₀)) =
          lexMultiIndexEquiv (fun s ↦ n (τ s)) (fun s ↦ idxA (τ s)) := by
        let hr : r ≤ d := by simpa using Fintype.card_le_of_injective α α.injective
        have h1 := lexMultiIndexEquiv_finSumFinEquiv
          (fun u : Fin (r + (d - r)) ↦ n (τ (finCongr (Nat.add_sub_of_le hr) u)))
          (fun u ↦ idxA (τ (finCongr (Nat.add_sub_of_le hr) u)))
        have h2 : (lexMultiIndexEquiv
            (fun u : Fin (r + (d - r)) ↦ n (τ (finCongr (Nat.add_sub_of_le hr) u)))
            (fun u ↦ idxA (τ (finCongr (Nat.add_sub_of_le hr) u)))).val =
            (lexMultiIndexEquiv (fun s ↦ n (τ s)) (fun s ↦ idxA (τ s))).val := by
          simp only [lexMultiIndexEquiv_val, lexStride_def]
          rw [← (finCongr (Nat.add_sub_of_le hr)).sum_comp]
          refine Finset.sum_congr rfl fun u _ ↦ congrArg ((idxA _).val * ·) ?_
          rw [Finset.prod_filter, Finset.prod_filter,
            ← (finCongr (Nat.add_sub_of_le hr)).prod_comp]
          exact Finset.prod_congr rfl fun v _ ↦ by by_cases huv : u < v <;> simp [huv]
        have hk_eq : (lexMultiIndexEquiv
            (fun t : Fin r ↦ n (τ (finCongr (Nat.add_sub_of_le hr) (finSumFinEquiv (.inl t)))))
            (fun t ↦ idxA (τ (finCongr (Nat.add_sub_of_le hr) (finSumFinEquiv (.inl t)))))).val =
            (lexMultiIndexEquiv (fun t ↦ n (α t)) k).val :=
          congrArg Fin.val (lexMultiIndexEquiv_eq_of_val
            (fun t : Fin r ↦ congrArg n (ontoContractPerm_castAdd α t))
            (fun t ↦ idxA (τ (finCongr (Nat.add_sub_of_le hr) (Fin.castAdd (d - r) t)))) k
            fun t ↦ (fin_dep_val_eq idxA ((ontoContractPerm_castAdd α t).trans
              (contractSplitEquiv_inr α t).symm)).trans (congrArg Fin.val (congrFun hA_inr t)))
        have hiL_eq : (lexMultiIndexEquiv
            (fun i : Fin (d - r) ↦
              n (τ (finCongr (Nat.add_sub_of_le hr) (finSumFinEquiv (.inr i)))))
            (fun i ↦
              idxA (τ (finCongr (Nat.add_sub_of_le hr) (finSumFinEquiv (.inr i)))))).val =
            urem₀.val :=
          congrArg Fin.val (lexMultiIndexEquiv_eq_of_val
            (fun i : Fin (d - r) ↦ congrArg n (ontoContractPerm_natAdd α i))
            (fun i ↦ idxA (τ (finCongr (Nat.add_sub_of_le hr) (Fin.natAdd r i))))
            (fun i ↦ Fin.cast (congrArg n (contractSplitEquiv_inl α i)) (iL i))
            fun i ↦ (fin_dep_val_eq idxA ((ontoContractPerm_natAdd α i).trans
              (contractSplitEquiv_inl α i).symm)).trans (congrArg Fin.val (congrFun hA_inl i)))
        have hdim_rem : (∏ i : Fin (d - r),
            n (τ (finCongr (Nat.add_sub_of_le hr) (finSumFinEquiv (.inr i))))) = Prem :=
          Finset.prod_congr rfl fun i _ ↦ congrArg n (ontoContractPerm_natAdd α i)
        ext
        rw [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, ← h2, h1,
          finProdFinEquiv_apply_val, hk_eq, hiL_eq, hdim_rem]
      rw [hidxτ, lexVecEquiv_lexMultiIndexEquiv, permuteModes_apply]
      exact (congrArg A (funext fun s ↦ by
        rw [← τ.apply_symm_apply s, Equiv.piCongrLeft_apply_apply])).trans hA_split.symm
    have h1R : ((kroneckerReindex
        (stpColMat (lexVecEquiv (fun t ↦ m (β t)) R (permuteModes R β B)))
        (1 : Matrix (Fin (Nat.lcm (∏ s, n (τ s)) Pm / Pm)) _ R)).submatrix
        (Fin.cast ((Nat.mul_div_cancel' (Nat.dvd_lcm_left (∏ s, n (τ s)) Pm)).trans
          (Nat.mul_div_cancel' (Nat.dvd_lcm_right (∏ s, n (τ s)) Pm)).symm)) id)
        (eInner (lexMultiIndexEquiv _ k, urem₀))
        (finProdFinEquiv (0, finCongr hdivR.symm urem₀)) =
        lexVecEquiv (fun t ↦ m (β t)) R (permuteModes R β B)
          ((finCongr (prod_permuteModes_of_equiv hdim)).symm (lexMultiIndexEquiv _ k')) := by
      have hcastR : Fin.cast
          ((Nat.mul_div_cancel' (Nat.dvd_lcm_left (∏ s, n (τ s)) Pm)).trans
            (Nat.mul_div_cancel' (Nat.dvd_lcm_right (∏ s, n (τ s)) Pm)).symm)
          (eInner (lexMultiIndexEquiv _ k, urem₀)) =
          finProdFinEquiv
            ((finCongr (prod_permuteModes_of_equiv hdim)).symm (lexMultiIndexEquiv _ k'),
             finCongr hdivR.symm urem₀) := by
        ext; simp [eInner, finProdFinEquiv_apply_val, hdivR, hk_val]
      rw [submatrix_apply, id_eq, hcastR, kroneckerReindex_apply_finProdFinEquiv,
        stpColMat_apply, Matrix.one_apply_eq, mul_one]
    have hk_eq : lexMultiIndexEquiv _ k' = lexMultiIndexEquiv _ k := Fin.ext hk_val
    rw [h1L, h1R, hk_eq]
  · intro urem _ hne
    obtain ⟨k, rfl⟩ := (lexMultiIndexEquiv (fun t ↦ n (α t))).surjective uα
    have hcastR : Fin.cast
        ((Nat.mul_div_cancel' (Nat.dvd_lcm_left (∏ s, n (τ s)) Pm)).trans
          (Nat.mul_div_cancel' (Nat.dvd_lcm_right (∏ s, n (τ s)) Pm)).symm)
        (eInner (lexMultiIndexEquiv _ k, urem)) =
        finProdFinEquiv ((finCongr hPm.symm) (lexMultiIndexEquiv _ k),
          finCongr hdivR.symm urem) := by
      ext; simp [eInner, finProdFinEquiv_apply_val, hdivR]
    have hne' : finCongr hdivR.symm urem ≠ finCongr hdivR.symm urem₀ :=
      fun h ↦ hne ((finCongr hdivR.symm).injective h)
    rw [submatrix_apply, id_eq, hcastR, kroneckerReindex_apply_finProdFinEquiv,
      Matrix.one_apply_ne hne', mul_zero, mul_zero]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- **Onto Contracted Product Semi-Tensor Corollary (`β = Equiv.refl (Fin r)`)**:
`V_C = (V_A * (W^τ)ᵀ) ⋉ V_Bᵀ` up to canonical `finCongr` casts when `∀ s, n s ≠ 0`. -/
theorem lexRowStackEquiv_hyperContract_refl_eq_semiTensor {n : Fin d → ℕ} {m : Fin r → ℕ}
    [Semiring R] (hn : ∀ s, n s ≠ 0) (α : Fin r ↪ Fin d)
    (hdim : ∀ t, n (α t) = m t) (A : ((i : Fin d) → Fin (n i)) → R)
    (B : ((j : Fin r) → Fin (m j)) → R) :
    reindex (finCongr (onto_semiTensor_row_eq (β := Equiv.refl (Fin r)) hdim hn))
      (finCongr (onto_semiTensor_col_eq (β := Equiv.refl (Fin r)) hdim hn))
      (semiTensor
        (lexRowStackEquiv n R A * (kroneckerPermMatrix n (ontoContractPerm α) R)ᵀ)
        (stpColMat (lexVecEquiv m R B))) =
      lexRowStackEquiv (hyperContractDims n m α (Equiv.refl (Fin r)).toEmbedding) R
        (hyperContract α (Equiv.refl (Fin r)).toEmbedding hdim A B) := by
  have h := lexRowStackEquiv_hyperContract_of_equiv_eq_semiTensor hn α (Equiv.refl (Fin r)) hdim A B
  have hB : (stpColMat (lexVecEquiv m R B) : Matrix (Fin (∏ t : Fin r, m t)) (Fin 1) R) =
      stpColMat (lexVecEquiv (fun t ↦ m ((Equiv.refl (Fin r)) t)) R
        (permuteModes R (Equiv.refl (Fin r)) B)) := by
    ext k j
    obtain ⟨idx, rfl⟩ := (lexMultiIndexEquiv m).surjective k
    have hL : stpColMat (lexVecEquiv m R B) (lexMultiIndexEquiv m idx) j = B idx :=
      (stpColMat_apply _ _ _).trans (lexVecEquiv_lexMultiIndexEquiv m B idx)
    let idx' : (t : Fin r) → Fin (m ((Equiv.refl (Fin r)) t)) := fun t ↦ idx t
    have hidx : (lexMultiIndexEquiv m idx : Fin (∏ t : Fin r, m ((Equiv.refl (Fin r)) t))) =
        lexMultiIndexEquiv (fun t ↦ m ((Equiv.refl (Fin r)) t)) idx' := rfl
    have hR : stpColMat (lexVecEquiv (fun t ↦ m ((Equiv.refl (Fin r)) t)) R
        (permuteModes R (Equiv.refl (Fin r)) B)) (lexMultiIndexEquiv m idx) j = B idx := by
      refine (stpColMat_apply _ _ _).trans ?_
      exact (congrArg _ hidx).trans
        ((lexVecEquiv_lexMultiIndexEquiv (fun t ↦ m ((Equiv.refl (Fin r)) t))
          (permuteModes R (Equiv.refl (Fin r)) B) idx').trans (permuteModes_apply _ B idx'))
    exact hL.trans hR.symm
  exact (congrArg (fun M ↦ reindex
    (finCongr (onto_semiTensor_row_eq (β := Equiv.refl (Fin r)) hdim hn))
    (finCongr (onto_semiTensor_col_eq (β := Equiv.refl (Fin r)) hdim hn))
    (semiTensor (lexRowStackEquiv n R A * (kroneckerPermMatrix n (ontoContractPerm α) R)ᵀ) M))
    hB).trans h

end LastFirstAndOnto

/-! ### 4. Concrete non-vacuity and faithfulness witnesses -/

section Witnesses

private lemma contractRemEmb_3_21 :
    contractRemEmb (⟨![2, 1], by decide⟩ : Fin 2 ↪ Fin 3) 0 = 0 := by
  have h0 := contractRemEmb_ne_apply (⟨![2, 1], by decide⟩ : Fin 2 ↪ Fin 3) 0 0
  have h1 := contractRemEmb_ne_apply (⟨![2, 1], by decide⟩ : Fin 2 ↪ Fin 3) 0 1
  change _ ≠ (2 : Fin 3) at h0; change _ ≠ (1 : Fin 3) at h1; omega

private lemma contractRemEmb_3_02 :
    contractRemEmb (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) 0 = 1 := by
  have h0 := contractRemEmb_ne_apply (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) 0 0
  have h1 := contractRemEmb_ne_apply (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) 0 1
  change _ ≠ (0 : Fin 3) at h0; change _ ≠ (2 : Fin 3) at h1; omega

/-- Concrete `2 × 3 × 4` and `4 × 5 × 3` two-mode hypermatrix contraction witness (contracting
modes `(2, 1)` of `A` with modes `(0, 2)` of `B` into shape `(2, 5)`). -/
theorem hyperContract_example_3_1_5_witness :
    let n : Fin 3 → ℕ := ![2, 3, 4]
    let m : Fin 3 → ℕ := ![4, 5, 3]
    let α : Fin 2 ↪ Fin 3 := ⟨![2, 1], by decide⟩
    let β : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
    let hdim : ∀ t : Fin 2, n (α t) = m (β t) := by decide
    let A : ((i : Fin 3) → Fin (n i)) → ℤ := fun i ↦
      ((i 0).val + 1 : ℤ) * ((i 1).val + 1) + (i 2).val
    let B : ((j : Fin 3) → Fin (m j)) → ℤ := fun j ↦
      ((j 0).val + 1 : ℤ) + ((j 1).val + 1) * ((j 2).val + 1)
    ∃ I₀ : (u : Fin ((3 - 2) + (3 - 2))) → Fin (hyperContractDims n m α β u),
      hyperContractDims n m α β = ![2, 5] ∧ hyperContract α β hdim A B I₀ ≠ 0 ∧
        reindex (finCongr (prod_hyperContractDims_inl n m α β))
          (finCongr (prod_hyperContractDims_inr n m α β))
          (lexMatricizeEquiv (hyperContractDims n m α β) finSumFinEquiv ℤ
            (hyperContract α β hdim A B)) =
          lexMatricizeEquiv n (contractSplitEquiv α) ℤ A *
            reindex (finCongr (prod_contractSplitEquivLeft_inl hdim)) (finCongr rfl)
              (lexMatricizeEquiv m (contractSplitEquivLeft β) ℤ B) := by
  intro n m α β hdim A B
  have hdims : hyperContractDims n m α β = ![2, 5] := by
    funext u; fin_cases u
    · change hyperContractDims n m α β (Fin.castAdd 1 0) = 2
      rw [hyperContractDims_castAdd, contractRemEmb_3_21]; rfl
    · change hyperContractDims n m α β (Fin.natAdd 1 0) = 5
      rw [hyperContractDims_natAdd, contractRemEmb_3_02]; rfl
  let I₀ : (u : Fin ((3 - 2) + (3 - 2))) → Fin (hyperContractDims n m α β u) := fun u ↦
    Fin.cast (congrFun hdims.symm u) ⟨0, by fin_cases u <;> decide⟩
  refine ⟨I₀, hdims, ?_, lexMatricizeEquiv_hyperContract α β hdim A B⟩
  rw [hyperContract_apply]
  let e2 : ((t : Fin 2) → Fin (n (α t))) ≃ Fin 4 × Fin 3 :=
    { toFun k := (k 0, k 1), invFun p t := match t with | 0 => p.1 | 1 => p.2,
      left_inv k := funext fun t ↦ by fin_cases t <;> rfl, right_inv _ := rfl }
  rw [← e2.symm.sum_comp, Fintype.sum_prod_type]
  have hA0 : ∀ p : Fin 4 × Fin 3, (hyperContractLeftIdx α β I₀ (e2.symm p) 0).val = 0 :=
    fun p ↦ (fin_dep_val_eq _ contractRemEmb_3_21.symm).trans
      (by rw [hyperContractLeftIdx_contractRemEmb]; rfl)
  have hA1 : ∀ p : Fin 4 × Fin 3, (hyperContractLeftIdx α β I₀ (e2.symm p) 1).val = p.2.val :=
    fun p ↦ (fin_dep_val_eq _ (rfl : (1 : Fin 3) = α 1)).trans
      (congrArg Fin.val (hyperContractLeftIdx_apply_emb α β I₀ (e2.symm p) 1))
  have hA2 : ∀ p : Fin 4 × Fin 3, (hyperContractLeftIdx α β I₀ (e2.symm p) 2).val = p.1.val :=
    fun p ↦ (fin_dep_val_eq _ (rfl : (2 : Fin 3) = α 0)).trans
      (congrArg Fin.val (hyperContractLeftIdx_apply_emb α β I₀ (e2.symm p) 0))
  have hB0 : ∀ p : Fin 4 × Fin 3, (hyperContractRightIdx α β hdim I₀ (e2.symm p) 0).val = p.1.val :=
    fun p ↦ (fin_dep_val_eq _ (rfl : (0 : Fin 3) = β 0)).trans <|
      (congrArg Fin.val (hyperContractRightIdx_apply_emb α β hdim I₀ (e2.symm p) 0)).trans
        (Fin.val_cast (hdim 0) (e2.symm p 0))
  have hB1 : ∀ p : Fin 4 × Fin 3, (hyperContractRightIdx α β hdim I₀ (e2.symm p) 1).val = 0 :=
    fun p ↦ (fin_dep_val_eq _ contractRemEmb_3_02.symm).trans
      (by rw [hyperContractRightIdx_contractRemEmb]; rfl)
  have hB2 : ∀ p : Fin 4 × Fin 3, (hyperContractRightIdx α β hdim I₀ (e2.symm p) 2).val = p.2.val :=
    fun p ↦ (fin_dep_val_eq _ (rfl : (2 : Fin 3) = β 1)).trans <|
      (congrArg Fin.val (hyperContractRightIdx_apply_emb α β hdim I₀ (e2.symm p) 1)).trans
        (Fin.val_cast (hdim 1) (e2.symm p 1))
  dsimp only [A, B]; simp only [hA0, hA1, hA2, hB0, hB1, hB2]; decide

/-- Concrete onto-contraction semi-tensor witness on `2 × 2` contracted at mode `0` with a
`2`-vector over `ℤ`: evaluates entry `(0, 0)` to `2 * 3 + 5 * 4 = 26`. -/
theorem onto_hyperContract_semiTensor_fin_two :
    let n : Fin 2 → ℕ := ![2, 2]
    let m : Fin 1 → ℕ := ![2]
    let α : Fin 1 ↪ Fin 2 := singleModeEmb 0
    let hdim : ∀ t : Fin 1, n (α t) = m t := fun t ↦ by fin_cases t; rfl
    let hn : ∀ s : Fin 2, n s ≠ 0 := by decide
    let A : ((i : Fin 2) → Fin (n i)) → ℤ := fun i ↦
      if (i 0).val = 0 then (i 1).val + 2 else 5
    let B : ((j : Fin 1) → Fin (m j)) → ℤ := fun j ↦ (j 0).val + 3
    let M := reindex (finCongr (onto_semiTensor_row_eq (β := Equiv.refl (Fin 1)) hdim hn))
      (finCongr (onto_semiTensor_col_eq (β := Equiv.refl (Fin 1)) hdim hn))
      (semiTensor
        (lexRowStackEquiv n ℤ A * (kroneckerPermMatrix n (ontoContractPerm α) ℤ)ᵀ)
        (stpColMat (lexVecEquiv m ℤ B)))
    M = lexRowStackEquiv (hyperContractDims n m α (Equiv.refl (Fin 1)).toEmbedding) ℤ
          (hyperContract α (Equiv.refl (Fin 1)).toEmbedding hdim A B) ∧
      ∃ c₀, M 0 c₀ = 26 := by
  intro n m α hdim hn A B M
  let β0 : Fin 1 ↪ Fin 1 := (Equiv.refl (Fin 1)).toEmbedding
  have heq : M = lexRowStackEquiv (hyperContractDims n m α β0) ℤ (hyperContract α β0 hdim A B) :=
    lexRowStackEquiv_hyperContract_refl_eq_semiTensor hn α hdim A B
  refine ⟨heq, ?_⟩
  have hrem : contractRemEmb α 0 = 1 := by rw [contractRemEmb_singleModeEmb]; rfl
  have hd0 : hyperContractDims n m α β0 0 = 2 := by
    change hyperContractDims n m α β0 (Fin.castAdd 0 0) = 2
    rw [hyperContractDims_castAdd, hrem]; rfl
  let I₀ : (u : Fin ((2 - 1) + (1 - 1))) → Fin (hyperContractDims n m α β0 u) := fun u ↦
    Fin.cast (by fin_cases u; exact hd0.symm) 0
  refine ⟨lexMultiIndexEquiv _ I₀, ?_⟩
  rw [heq, lexRowStackEquiv_apply, lexVecEquiv_lexMultiIndexEquiv,
    hyperContract_apply α β0 hdim A B I₀]
  let e1 : ((t : Fin 1) → Fin (n (α t))) ≃ Fin 2 :=
    { toFun k := k 0, invFun z _ := z,
      left_inv k := funext fun t ↦ by fin_cases t; rfl, right_inv _ := rfl }
  rw [← e1.symm.sum_comp, Fin.sum_univ_two]
  have hl0 : ∀ z : Fin 2, (hyperContractLeftIdx α β0 I₀ (e1.symm z) 0).val = z.val :=
    fun z ↦ congrArg Fin.val (hyperContractLeftIdx_apply_emb α β0 I₀ (e1.symm z) 0)
  have hl1 : ∀ z : Fin 2, (hyperContractLeftIdx α β0 I₀ (e1.symm z) 1).val = 0 :=
    fun z ↦ (fin_dep_val_eq _ hrem.symm).trans (by rw [hyperContractLeftIdx_contractRemEmb]; rfl)
  have hr0 : ∀ z : Fin 2, (hyperContractRightIdx α β0 hdim I₀ (e1.symm z) 0).val = z.val :=
    fun z ↦ (congrArg Fin.val (hyperContractRightIdx_apply_emb α β0 hdim I₀ (e1.symm z) 0)).trans
      (Fin.val_cast (hdim 0) (e1.symm z 0))
  dsimp only [A, B]; simp only [hl0, hl1, hr0]; decide

end Witnesses

end Matrix
