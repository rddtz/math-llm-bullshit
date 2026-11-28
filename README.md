# math-llm-bullshit

Another LLM Conjecture Solver Repo.

A human coordinates AI agents that hunt for open conjectures,
attack them with computation and proofs, and verify the results
independently. Live site: https://rddtz.github.io/math-llm-bullshit/

Results so far:

- Cazenave Conjecture 2 (lambda_2(A) <= mu_1(L) - 2) is false: 11-vertex counterexample, exact certificate; the optimal constant is 1 (proved).
  Paper: papers/cazenave-c2.pdf
- Akbari, Darougheh, de Lima, Tracina, Problem 2: exactly 12 connected graphs have
  m_G[0, d_1] = 3. Paper: papers/akbari-q.pdf
- Max n+ of reduced graphs with n- = 4: our search gives 11 (pending independent verification).

Each problem's code, data and notes are in problems/; Lean files in lean/.

Author: Rayan Raddatz, with AI assistance.
