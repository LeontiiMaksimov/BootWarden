# Security policy

BootWarden is a security tool. A bug that makes it report `MATCH` when it
should not, that lets a baseline change without an explicit action, or
that weakens the store, is a vulnerability.

## Supported versions

Only the latest release on the default branch is supported. Versions
before 0.2.0 (`efisigner`) have known design flaws (see
[CHANGELOG.md](CHANGELOG.md)) and must not be used.

## Reporting a vulnerability

Please report privately first.

1. Use GitHub's private vulnerability reporting for this repository
   ("Report a vulnerability" under the Security tab), if it is enabled.
2. If it is not enabled, open an issue that only says you would like to
   report a security problem, without details, and wait for a private
   channel.

Please include:

- the BootWarden version (`bootwarden --version`) and how it was built;
- what you did, what you expected and what happened;
- the layout of the disk involved (output of `bootwarden devices`, with
  identifiers redacted if you prefer);
- whether the problem needs physical access, the store password, or
  neither.

No response time is promised; this is a volunteer project.

## What counts

In scope:

- a false `MATCH`, or exit code 0, when an enrolled target changed or
  could not be measured;
- a baseline that changes without `enroll` or `accept`;
- reading or forging the store without the password; a store that opens
  after it was modified;
- BootWarden writing to the disk under test;
- crashes, hangs or memory exhaustion caused by data on the disk under
  test or by a modified store file;
- output from the disk under test (file names, labels) that reaches the
  terminal unescaped;
- anything in [docs/DESIGN.md](docs/DESIGN.md) that the code does not
  actually do.

Out of scope, because BootWarden does not claim to defend against them
(see [docs/THREAT_MODEL.md](docs/THREAT_MODEL.md)):

- compromised firmware or hardware;
- a compromised live system or a modified BootWarden binary;
- an attacker who knows the store password;
- replacing the store with an older copy of itself (documented
  limitation; ideas for improving detection are welcome as normal
  issues).

## Verifying what you run

There are no signed releases. Build from source with
`cargo build --release --locked` on a machine you trust, and keep the
binary on the live USB you control.
