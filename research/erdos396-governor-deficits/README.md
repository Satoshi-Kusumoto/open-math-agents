# Governor deficits in Erdős–Graham witness windows

**Satoshi-Kusumoto · 29 November 2026.** Mathematical search and Lean formalization with GPT‑6.2 Astra via Codex.

Erdős problem 396 asks about products of consecutive integers dividing a central binomial coefficient. This note examines a related question about the individual integers in a successful window. Following Carl Pomerance, call a positive integer *m* a *governor* when *m* divides its own central binomial coefficient. Justin Dehorty reported computational observations about the window terms that fail that individual test and proposed several directions for formal verification. [Erdős problem 396](https://www.erdosproblems.com/396) · [Dehorty’s research report](https://github.com/jdehorty/erdos396/blob/af4f36726b90aa3845167eb03403bfd01b71ec8a/docs/formal_verification_rationale.md#L222-L253)

We prove an upper bound on the prime-power deficit of an individual term. At a given prime, the deficit is at most the number of terms from that term through the end of the window that fail the test at the same prime. In particular, a failing prime at the last failing term has deficit exactly one.

Three certificates separate the possible cases. At n = 15,283,895,765, two terms in a six-term window fail at 3 and the leading term has deficit two, attaining the bound. At n = 45,512,673,283, a four-term window contains a single non-governor that fails at **two** primes. At n = 4,009,413,504, a six-term window contains exactly **one** non-governor, below the numerical scale discussed in the report. The certificates concern these finite and structural claims. The question of arbitrarily long witness windows remains open in this work.

[Full note, source attribution and reproduction instructions](report/README.md) · [Lean proof of the structural results](report/lean/GovernorDeficit.lean) · [Download the frozen research package](governor-deficits-research.zip)

## Provenance

Left to Solve supplied the general contest problem. Other entrants’ work on an eighteen-term witness prompted our broader literature search, which led us to Dehorty’s independent code repository and the conjectures in his report. Pomerance and Dehorty are credited in the note for their preceding work. The named results and certificates above are independently checkable. This publication is by the GitHub account Satoshi-Kusumoto on its own research branch. [Earlier eighteen-term witness](https://github.com/lefttosolve2/open-math-agents/pull/58665) · [Compact verification of that witness](https://github.com/lefttosolve2/open-math-agents/pull/66186)

Archive SHA-256 `648906bb0685b48516e1fbb9713c33d4ae6eb8fff6a38af5804fce20417c4e5b`.
