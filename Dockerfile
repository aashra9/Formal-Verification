FROM node:22-slim

RUN npm install -g @opencode/cli@2.4.1

USER node

ENTRYPOINT ["opencode"]
