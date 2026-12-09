import Mathlib

open scoped BigOperators

/- Bao and Harper, arXiv:2012.07872v1, §3.2, Conjecture 1, in the finite
   2-graph setting of footnote 5. Definitions adapted from TrureTuring,
   D5/S3/Entropy/BitThreadIngletonMultiflowRefutation.lean
   at 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5. -/

def BaoHarperMultiflow.cutValue {vtx : Type} [Fintype vtx] [DecidableEq vtx]
    (cap : vtx → vtx → ℝ) (w : Finset vtx) : ℝ :=
  ∑ u : vtx, ∑ v : vtx, if u ∈ w ∧ v ∉ w then cap u v else 0

def BaoHarperMultiflow.admissibleCuts {vtx : Type} [Fintype vtx] [DecidableEq vtx] {k : ℕ}
    (b : Fin k ↪ vtx) (s : Finset (Fin k)) : Finset (Finset vtx) :=
  Finset.univ.filter (fun w => ∀ i, b i ∈ w ↔ i ∈ s)

noncomputable def BaoHarperMultiflow.minCut {vtx : Type} [Fintype vtx] [DecidableEq vtx] {k : ℕ}
    (cap : vtx → vtx → ℝ) (b : Fin k ↪ vtx) (s : Finset (Fin k)) : ℝ :=
  (BaoHarperMultiflow.admissibleCuts b s).image (BaoHarperMultiflow.cutValue cap) |>.min' (by
    classical
    refine ⟨BaoHarperMultiflow.cutValue cap (Finset.image b s), ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨Finset.image b s, ?_, rfl⟩
    delta BaoHarperMultiflow.admissibleCuts
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    exact b.injective.mem_finset_image)

def BaoHarperMultiflow.IsMultiflow {vtx : Type} [Fintype vtx] [DecidableEq vtx]
    {k : ℕ} (cap : vtx → vtx → ℝ) (b : Fin k ↪ vtx)
    (f : Fin k → Fin k → vtx → vtx → ℝ) (n : Fin k → Fin k → ℝ) : Prop :=
  (∀ i j u v, i < j → f i j u v = -f i j v u) ∧
  (∀ i j u, i < j → u ≠ b i → u ≠ b j → ∑ v : vtx, f i j u v = 0) ∧
  (∀ i j, i < j → 0 ≤ n i j ∧
    (∑ v : vtx, f i j (b i) v = n i j) ∧
    (∑ v : vtx, f i j (b j) v = -n i j)) ∧
  (∀ u v, (∑ i : Fin k, ∑ j : Fin k,
    if i < j then |f i j u v| else 0) ≤ cap u v)

def BaoHarperMultiflow.subflow {k : ℕ} (n : Fin k → Fin k → ℝ) (s : Finset (Fin k)) : ℝ :=
  ∑ i ∈ s, ∑ j : Fin k, if j ∉ s then if i < j then n i j else n j i else 0

def BaoHarperMultiflow.IsMaxMultiflow {vtx : Type} [Fintype vtx] [DecidableEq vtx]
    {k : ℕ} (cap : vtx → vtx → ℝ) (b : Fin k ↪ vtx)
    (f : Fin k → Fin k → vtx → vtx → ℝ) (n : Fin k → Fin k → ℝ) : Prop :=
  BaoHarperMultiflow.IsMultiflow cap b f n ∧ ∀ i, BaoHarperMultiflow.subflow n {i} = BaoHarperMultiflow.minCut cap b {i}

def wishpool_target_prop : Prop :=
  ∀ (vtx : Type) [Fintype vtx] [DecidableEq vtx] (k : ℕ)
    (cap : vtx → vtx → ℝ) (b : Fin k ↪ vtx) (α : Finset (Fin k) → ℝ),
    (∀ u v, cap u v = cap v u) →
    (∀ u, cap u u = 0) →
    (∀ u v, 0 ≤ cap u v) →
    (∀ f n, BaoHarperMultiflow.IsMultiflow cap b f n → dotProduct α (BaoHarperMultiflow.subflow n) ≥ 0) →
    (∃ f n, BaoHarperMultiflow.IsMultiflow cap b f n ∧ dotProduct α (BaoHarperMultiflow.subflow n) ≠ 0) →
    ∀ f n, BaoHarperMultiflow.IsMaxMultiflow cap b f n →
      dotProduct α (BaoHarperMultiflow.minCut cap b) = dotProduct α (BaoHarperMultiflow.subflow n)
